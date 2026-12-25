"""Puts the files in src/ together into tree_app.py, the only file the server needs.

Run  python build.py  after every change in src/. Never edit tree_app.py itself.
"""

import base64
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def text(name):
    return (HERE / "src" / name).read_text(encoding="utf-8")


page = text("page.html").replace("/*TEXTS*/", text("texts.js")).replace("/*CAMELLIAS*/", "".join(map(text, ("camellia.js", "camfacts.js", "lists.js"))))
login, trees, pictures, camellias, wild = (text(name) for name in ("login.html", "trees.txt", "pictures.txt", "camellias.txt", "species.txt"))
assert '"""' not in page + login + trees + pictures + camellias + wild, "Triple quotes would end the Python string"
icon = base64.b64encode((HERE / "src" / "icon.png").read_bytes()).decode()
lines = "\n".join('    "%s"' % icon[i:i + 100] for i in range(0, len(icon), 100))

result = HERE / "tree_app.py"
result.write_bytes((
    text("server.py")
    + "\n\n# --- The page ------------------------------------------------------------------\n\nICON = (\n"
    + lines + '\n)\n\nPAGE = r"""' + page + '"""\n\nLOGIN = r"""' + login + '"""\n\nGUIDE = read_guide(r"""' + trees + '""", r"""' + pictures + '""")\n\nCAMELLIAS = read_camellias(r"""' + camellias + '""")\n\nWILD = read_wild(r"""' + wild + '""")\n'
    + '\n\nif __name__ == "__main__":\n    main()\n'
).encode("utf-8"))
subprocess.run([sys.executable, str(result), "--check"], check=True)
