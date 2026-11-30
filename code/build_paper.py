"""Build en/paper.{tex,pdf} from PAPER.md.

Run "python code/build_paper.py" with Pandoc and Tectonic on PATH. Both
executables can also be supplied by path. Tectonic resolves its standard TeX
bundle on first use.

To compile the TeX directly, keep the supplied figures/ directory next to the
en/ directory, change into en/ and run "tectonic paper.tex".
"""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
PREAMBLE = r"""\documentclass[11pt,a4paper]{article}
\usepackage[left=23mm,right=23mm,top=20mm,bottom=20mm]{geometry}
\usepackage{amsmath,amssymb,graphicx,booktabs,longtable,array,calc,xcolor}
\usepackage{fontspec}
\linespread{0.965}
\usepackage{hyperref}
\definecolor{linkink}{HTML}{16536B}
\hypersetup{unicode=true,colorlinks=true,urlcolor=linkink,linkcolor=linkink,
 pdfauthor={},pdftitle={TITLE},pdfsubject={SUBJECT}}
\urlstyle{same}
\graphicspath{{../figures/}{figures/}}
\setlength{\parindent}{0pt}
\setlength{\parskip}{0.38em plus 0.10em minus 0.08em}
\setlength{\emergencystretch}{2em}
\setcounter{secnumdepth}{-1}
\setcounter{tocdepth}{1}
\newcommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\providecommand{\pandocbounded}[1]{#1}
\setlength{\LTpre}{0.3em}
\setlength{\LTpost}{0.3em}
\raggedbottom
\begin{document}
{\raggedright\fontsize{24}{28}\selectfont\bfseries TITLE\par}
\vspace{0.4em}
SUBTITLEBYLINE{\small EDITION\par}
\vspace{0.3em}
"""

APPENDICES = {"TWO-SCALE.md": ("appendix-a", "Appendix A"),
              "EQUAL-WEIGHTS.md": ("appendix-b", "Appendix B")}


def edition_source(pandoc):
    source = ROOT / "PAPER.md"
    lines = source.read_text(encoding="utf-8").splitlines()
    title = lines[0].removeprefix("# ").strip()
    # An optional italic subtitle precedes the bold byline in the front matter.
    start = next(i for i, line in enumerate(lines) if line.startswith("## "))
    front_matter = "\n".join(lines[1:start]).lstrip()
    subtitle_line = re.match(r"\*([^*\n]+)\*\n", front_matter)
    subtitle = subtitle_line[1] if subtitle_line else ""
    if subtitle_line:
        front_matter = front_matter[subtitle_line.end():].lstrip()
    byline = re.match(r"\*\*([^*\n]+)\*\*(?:\n|$)", front_matter)
    author = byline[1] if byline else ""
    body = "\n".join(lines[start:]) + "\n"
    body = re.sub(r"\\\x60([A-Za-z][A-Za-z0-9_.]+)\\\x60", lambda m: "\x60"+m[1]+"\x60", body)
    body = re.sub(r"^(## Appendix ([AB])\.[^\n]*)$", lambda m: f"{m[1]} {{#appendix-{m[2].lower()}}}", body,
                  flags=re.MULTILINE)

    def reference(match):
        label, path = match.groups()
        if path.startswith(("https://", "http://", "#")):
            return match[0]
        if path in APPENDICES:
            anchor, name = APPENDICES[path]
            return f"[{name}](#{anchor})"
        return f"{label} (companion file \x60{path}\x60)"

    body = re.sub(r"(?<!!)\[([^\]\n]+)\]\(([^)\s]+)\)", reference, body)
    body = re.sub(r"^!\[[^\n]*\]\(figures/(.+)\.png\)\s*$",
                  lambda m: "\\begin{center}\n\\includegraphics[width=\\linewidth]{" +
                  m[1] + ".pdf}\n\\end{center}\n", body, flags=re.MULTILINE)
    flags = ["--from=markdown+raw_tex+tex_math_dollars", "--to=latex",
             "--top-level-division=chapter", "--wrap=none"]
    latex = subprocess.run([pandoc, *flags], input=body, encoding="utf-8", stdout=subprocess.PIPE,
                           check=True).stdout
    latex = latex.replace("≥", r"\ensuremath{\geq}").replace("≤", r"\ensuremath{\leq}")
    # Keep the comparison table and its caption on the same page.
    energy_table = (r"(\\textbf\{Table 1\.\}[^\n]*\n\n\{\\def\\LTcaptype[^\n]*\n"
                    r"\\begin\{longtable\}.*?\\end\{longtable\}\n\})")
    latex = re.sub(energy_table, r"\\noindent\\begin{minipage}{\\linewidth}\n\1\n\\end{minipage}\\par",
                   latex, count=1, flags=re.DOTALL)
    # Keep the explanation of the two panels on the same page as the vector figure.
    latex = re.sub(r"(\\begin\{center\}\s*\\includegraphics.+?\\end\{center\})\s*\n\s*\n([^\n]+)",
                   lambda m: "\\noindent\\begin{minipage}{\\linewidth}\n" + m[1] +
                   "\n{\\small " + m[2] + "\\par}\n\\end{minipage}\\par",latex,flags=re.DOTALL)
    # The Markdown title occupied h1. In book-like Pandoc output h2=section.
    date = "Research manuscript · 30 November 2026"
    printed_author = f"{{\\large {author}\\par}}\n\\vspace{{0.25em}}\n" if author else ""
    printed_subtitle = f"{{\\raggedright\\fontsize{{13}}{{16}}\\selectfont {subtitle}\\par}}\n\\vspace{{0.4em}}\n" if subtitle else ""
    prepared = (PREAMBLE.replace("pdfauthor={}", f"pdfauthor={{{author}}}").replace("SUBTITLE", printed_subtitle)
                .replace("BYLINE", printed_author).replace("SUBJECT", subtitle or "Five-point energy minimization on the sphere")
                .replace("TITLE",title).replace("EDITION",date))
    if "OpenAI Codex" not in body:
        disclosure = ("\n\\section*{AI assistance}\nOpenAI Codex assisted with literature searches, "
                      "mathematical derivations, formal verification and drafting. The manuscript "
                      "and accompanying verification record specify the scope of the checks. "
                      "Submission authorship has not been supplied for this edition.\n")
        latex += disclosure
    return prepared + latex + "\n\\end{document}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pandoc", default="pandoc")
    parser.add_argument("--tectonic", default="tectonic")
    parser.add_argument("--tex-only", action="store_true")
    parser.add_argument("--lang", choices=["en"], default="en")
    args = parser.parse_args()
    destination = ROOT / args.lang
    destination.mkdir(exist_ok=True)
    tex = destination / "paper.tex"
    tex.write_text(edition_source(args.pandoc), encoding="utf-8")
    if not args.tex_only:
        with tempfile.TemporaryDirectory() as temporary:
            subprocess.run([args.tectonic,"--keep-logs","--outdir",temporary,tex.name],cwd=destination,check=True)
            shutil.copyfile(Path(temporary)/"paper.pdf", destination/"paper.pdf")


if __name__ == "__main__":
    main()
