// Appended to Machine.js by Studio.lean, which also defines `machinePage`.
export default function CircuitsOverTime() {
  const ref = React.useRef(null);
  React.useEffect(() => {
    const shadow = ref.current.shadowRoot || ref.current.attachShadow({mode: "open"});
    const doc = new DOMParser().parseFromString(machinePage, "text/html"), style = document.createElement("style");
    style.textContent = doc.querySelector("style").textContent.replace(":root{", ":host{").replace("body{", "main{");
    const main = document.importNode(doc.querySelector("main"), true);
    shadow.replaceChildren(style, main);
    mountMachine(main, "rule30", false);
    return () => shadow.replaceChildren();
  }, []);
  return React.createElement("div", {ref});
}
