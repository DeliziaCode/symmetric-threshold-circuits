"""Assemble README_isolated_vertices.md from the parts; fill {{size path}} and {{time name}} from the files and from the recorded runtimes."""
import os, re, sys, json
PKG = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
def size(p):
    full = os.path.join(PKG, p)
    if os.path.isdir(full):
        t = sum(os.path.getsize(os.path.join(d, f)) for d, _, fs in os.walk(full) for f in fs)
    else:
        t = os.path.getsize(full)
    return ("%.1f MB" % (t / 1e6)) if t >= 1e6 else ("%d KB" % max(1, round(t / 1e3))) if t >= 1e3 else "%d bytes" % t
times = json.load(open(os.path.join(PKG, "isolated_vertices", "readme_parts", "times.json")))
order = ["00-intro", "measures", "orbit", "types", "upper", "circuits", "rays", "relax", "lift15", "small9", "small567", "small8"]
out = []
for name in order:
    p = os.path.join(PKG, "isolated_vertices", "readme_parts", name + ".md")
    if not os.path.exists(p):
        print("missing part", name); continue
    out.append(open(p).read().rstrip() + "\n")
txt = "\n".join(out)
txt = re.sub(r"\{\{size ([^}]+)\}\}", lambda m: size(m.group(1)), txt)
txt = re.sub(r"\{\{time ([^}]+)\}\}", lambda m: times.get(m.group(1), "?"), txt)
txt = txt.replace("{{circuits_runtime}}", times.get("circuits", "?"))
open(os.path.join(PKG, "README_isolated_vertices.md"), "w").write(txt)
print("wrote README_isolated_vertices.md", len(txt), "bytes; unresolved:", re.findall(r"\{\{[^}]+\}\}", txt))
