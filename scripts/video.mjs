// Render clips and the group picture frame by frame, independent of machine speed.
// Usage: node scripts/video.mjs OUTPUT_DIR [life sorter multiplier8 rule90 tree adder multiplier rule30 reveal showcase picture]
// Needs ffmpeg and Chrome (set CHROME to its path if it is somewhere unusual).
import {spawn} from 'node:child_process';
import {mkdtempSync, mkdirSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve} from 'node:path';
import {once} from 'node:events';

const [dir = "media", ...pick] = process.argv.slice(2), want = k => !pick.length || pick.includes(k);
const W = 1920, H = 1080, FPS = 30, out = resolve(dir);
mkdirSync(out, {recursive: true});
const ease = x => { x = Math.max(0, Math.min(1, x)); return x * x * (3 - 2 * x); };
const mix = (a, b, x) => a + (b - a) * ease(x);
// Each scene maps 0..1 to simulator time (in gate delays) and a camera.
const scenes = {
  life: {sec: 14, at: p => ({name: "life", time: 209 * Math.min(1, p * 1.15), shown: 21, yaw: mix(-.3, -1.0, p / .8), pitch: mix(.12, .5, p / .8)})},
  sorter: {sec: 9, at: p => ({name: "sorter", time: 4 + 74 * p, yaw: mix(-.15, -.7, p), pitch: mix(.08, .3, p), shown: 4})},
  multiplier8: {sec: 11, at: p => ({name: "multiplier8", time: 40 + 128 * p, yaw: mix(-.85, -.2, p), pitch: mix(.42, .2, p), shown: 3})},
  rule90: {sec: 10, at: p => ({name: "rule90", time: 63 * Math.min(1, p * 1.15), yaw: mix(-.45, -1.5, (p - .3) / .5), pitch: mix(.25, .03, (p - .3) / .5)})},
  tree: {sec: 8, at: p => ({name: "tree", time: 10 + 62 * p, yaw: mix(-.75, -.25, p), pitch: mix(.35, .15, p), shown: 4})},
  adder: {sec: 10, at: p => ({name: "adder", time: 63 * p, yaw: mix(-.25, -.8, p), pitch: mix(.12, .34, p), shown: 4})},
  multiplier: {sec: 11, at: p => ({name: "multiplier", time: 19 + 95 * p, yaw: mix(-.95, -.35, p), pitch: mix(.4, .22, p), shown: 4})},
  // Swing round to the side, where the registers' trails draw the Rule 30 pattern.
  rule30: {sec: 11, at: p => ({name: "rule30", time: 63 * Math.min(1, p * 1.15), yaw: mix(-.5, -1.5, (p - .35) / .5), pitch: mix(.25, .03, (p - .35) / .5), shown: 16, tape: true})},
  group: {sec: 9, at: p => ({group: true, phase: .3 + .42 * p, turn: mix(-.12, .2, p)})}
};

const profile = mkdtempSync(join(tmpdir(), "lean-gct-chrome-"));
const chrome = spawn(process.env.CHROME || "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
  ["--headless=new", "--remote-debugging-port=0", `--user-data-dir=${profile}`, "--no-first-run", "--hide-scrollbars", "about:blank"],
  {stdio: ["ignore", "ignore", "pipe"]});
let socket;
try {
  const url = await new Promise((ok, no) => {
    let log = "";
    chrome.on("error", no); chrome.on("exit", () => no(Error("Chrome exited early.\n" + log)));
    chrome.stderr.on("data", d => { log += d; const m = log.match(/ws:\/\/\S+/); if (m) ok(m[0]); });
  });
  socket = new WebSocket(url);
  await once(socket, "open");
  let id = 0; const waiting = new Map();
  socket.onmessage = e => { const m = JSON.parse(e.data), w = waiting.get(m.id); if (w) { waiting.delete(m.id); m.error ? w[1](Error(m.error.message)) : w[0](m.result); } };
  const send = (method, params = {}, sessionId) => new Promise((ok, no) => { waiting.set(++id, [ok, no]); socket.send(JSON.stringify({id, method, params, sessionId})); });
  const {targetId} = await send("Target.createTarget", {url: new URL("../docs/circuits.html", import.meta.url).href});
  const {sessionId} = await send("Target.attachToTarget", {targetId, flatten: true});
  const run = async expression => {
    const r = await send("Runtime.evaluate", {expression, awaitPromise: true, returnByValue: true}, sessionId);
    if (r.exceptionDetails) throw Error(r.exceptionDetails.exception?.description || r.exceptionDetails.text);
    return r.result.value;
  };
  for (let k = 0; !(await run("!!document.querySelector('#machine')?.film")); k++) {
    if (k > 100) throw Error("The page did not load.");
    await new Promise(r => setTimeout(r, 100));
  }
  await run(`{const p=document.querySelector('#play');if(p.textContent==='Pause')p.click();
    window.sheet=(w,h)=>{const c=document.createElement('canvas');c.width=w;c.height=h;return c};
    window.page=sheet(${W},${H});
    window.frame=(c,o,fade,type,q)=>{const g=c.getContext('2d'),w=c.width,h=c.height,film=document.querySelector('#machine').film;
      g.globalAlpha=1;g.fillStyle='#090e17';g.fillRect(0,0,w,h);
      if(o.group)film.group(g,w,h,o.phase,o.turn);
      else{film.shot(g,0,0,w,h,{zoom:1,...o});g.textAlign='right';g.textBaseline='bottom';g.fillStyle='#9fb4cc';
        g.font='24px -apple-system,sans-serif';g.fillText('github.com/keithadler/lean-gct',w-48,h-36);g.textAlign='left'}
      if(fade<1){g.globalAlpha=1-fade;g.fillStyle='#090e17';g.fillRect(0,0,w,h);g.globalAlpha=1}
      return c.toDataURL(type,q).split(',')[1]};0}`);

  async function clip(name, list) {
    const file = join(out, name + ".mp4");
    const ff = spawn("ffmpeg", ["-y", "-loglevel", "error", "-f", "image2pipe", "-c:v", "mjpeg", "-r", FPS, "-i", "-",
      "-vf", "scale=out_color_matrix=bt709:out_range=tv,format=yuv420p", "-c:v", "libx264", "-crf", "17", "-preset", "slow",
      "-color_primaries", "bt709", "-color_trc", "bt709", "-colorspace", "bt709", "-movflags", "+faststart", file],
      {stdio: ["pipe", "inherit", "inherit"]});
    const closed = once(ff, "close");
    for (const key of list) {
      const s = scenes[key], n = s.sec * FPS;
      for (let i = 0; i < n; i++) {
        const fade = list.length > 1 ? Math.min(1, (i + 1) / 12, (n - i) / 12) : 1;
        const jpg = await run(`frame(page,${JSON.stringify(s.at(i / (n - 1)))},${fade},'image/jpeg',.96)`);
        if (!ff.stdin.write(Buffer.from(jpg, "base64"))) await once(ff.stdin, "drain");
      }
    }
    ff.stdin.end();
    const [code] = await closed;
    if (code) throw Error("ffmpeg failed with code " + code);
    console.log(file);
  }
  if (want("picture")) {
    const png = await run("frame(sheet(2400,1350),{group:true,phase:.68,turn:0},1,'image/png')");
    writeFileSync(join(out, "circuits-together.png"), Buffer.from(png, "base64"));
    console.log(join(out, "circuits-together.png"));
  }
  for (const k of Object.keys(scenes).filter(k => k !== "group")) if (want(k)) await clip(k, [k]);
  if (want("reveal")) await clip("reveal", ["adder", "multiplier", "rule30", "group"]);
  if (want("showcase")) await clip("showcase", ["life", "multiplier8", "sorter", "rule90", "group"]);
} finally {
  socket?.close();
  if (chrome.exitCode === null) { const gone = once(chrome, "exit"); chrome.kill(); await gone; }
  rmSync(profile, {recursive: true, force: true, maxRetries: 5, retryDelay: 200});
}
