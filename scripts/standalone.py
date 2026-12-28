"""Package the same widget for GitHub Pages and offline use, without the React adapter."""
from pathlib import Path

root = Path(__file__).resolve().parents[1]
js = (root / "widget/Circuit.js").read_text().split("export default function")[0]
js = js.replace("import * as React from 'react';", "")
js = "const generations = " + (root / "widget/Rule30.json").read_text() + ";\n" + js
html = """<!doctype html>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Circuit → Polynomial · Lean GCT</title>
<style>body{margin:0;background:#070e18;padding:clamp(6px,2vw,32px)}#widget{max-width:1200px;margin:auto}</style>
<div id="widget"></div><script>
""" + js + "const gen = new URLSearchParams(location.search).get('generation');\nmount(document.getElementById('widget'),/^[1-9][0-9]*$/.test(gen)&&Number(gen)>=6&&Number(gen)<=10000?'Rule30('+gen+')':/^[2-5]$/.test(gen)?generations[Number(gen)-1].source:undefined);\n</script>\n"
for path in ("Circuit.html", "docs/index.html"):
    (root / path).write_text(html, encoding="utf-8")

# The circuits-over-time page has its own engine and shares nothing with the widget above.
page = (root / "widget/Machine.html").read_text(encoding="utf-8")
engine = (root / "widget/Machine.js").read_text(encoding="utf-8")
(root / "docs/circuits.html").write_text(page.replace("/*MACHINE*/", engine), encoding="utf-8")
