"""Build en/paper.{tex,pdf} and zh/paper.{tex,pdf} from the Markdown originals.

Run "python code/build_paper.py" with Pandoc and Tectonic on PATH. Both
executables can also be supplied by path. Tectonic resolves its standard TeX
bundle on first use. The Chinese edition uses the Windows SimSun and SimHei
faces when available and otherwise requests the open Fandol family.

To compile the TeX directly, keep the supplied figures/ directory next to the
edition directory, change into en/ or zh/ and run "tectonic paper.tex".
"""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
PREAMBLE = r"""\documentclass[11pt,a4paper]{article}
\usepackage[left=24mm,right=24mm,top=21mm,bottom=22mm]{geometry}
\usepackage{amsmath,amssymb,graphicx,booktabs,longtable,array,calc,xcolor}
\usepackage{fontspec}
LANGUAGE
\usepackage{hyperref}
\definecolor{linkink}{HTML}{16536B}
\hypersetup{unicode=true,colorlinks=true,urlcolor=linkink,linkcolor=linkink,
 pdfauthor={},pdftitle={TITLE},pdfsubject={Five-point energy minimization on the sphere}}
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
{\raggedright\fontsize{TITLESIZE}{28}\selectfont\bfseries TITLE\par}
\vspace{0.4em}
BYLINE{\small EDITION\par}
\vspace{0.3em}
"""

CHINESE = r"""\usepackage{xeCJK}
\IfFontExistsTF{SimSun}
  {\setCJKmainfont[BoldFont=SimHei]{SimSun}}
  {\setCJKmainfont[BoldFont=FandolSong-Bold.otf]{FandolSong-Regular.otf}}
\xeCJKsetup{PunctStyle=kaiming}
"""

APPENDICES = {"TWO-SCALE.md": ("appendix-a", "Appendix A", "英文全文附录 A"),
              "EQUAL-WEIGHTS.md": ("appendix-b", "Appendix B", "英文全文附录 B")}


def edition_source(lang, pandoc):
    chinese = lang == "zh"
    source = ROOT / ("PAPER.zh-CN.md" if chinese else "PAPER.md")
    lines = source.read_text(encoding="utf-8").splitlines()
    title = lines[0].removeprefix("# ").strip()
    # The front matter may begin with a bold author byline after the title.
    start = next(i for i, line in enumerate(lines) if line.startswith("## "))
    byline = re.match(r"\*\*([^*\n]+)\*\*(?:\n|$)", "\n".join(lines[1:start]).lstrip())
    author = byline[1] if byline else ""
    body = "\n".join(lines[start:]) + "\n"
    body = re.sub(r"\\\x60([A-Za-z][A-Za-z0-9_.]+)\\\x60", lambda m: "\x60"+m[1]+"\x60", body)
    if not chinese:
        body = re.sub(r"^(## Appendix ([AB])\.[^\n]*)$", lambda m: f"{m[1]} {{#appendix-{m[2].lower()}}}", body,
                      flags=re.MULTILINE)

    def reference(match):
        label, path = match.groups()
        if path.startswith(("https://", "http://", "#")):
            return match[0]
        if path in APPENDICES:
            anchor, name, translation = APPENDICES[path]
            return translation if chinese else f"[{name}](#{anchor})"
        if path == "PAPER.md" and chinese:
            return "英文全文"
        return f"{label}（配套文件 \x60{path}\x60）" if chinese else f"{label} (companion file \x60{path}\x60)"

    body = re.sub(r"(?<!!)\[([^\]\n]+)\]\(([^)\s]+)\)", reference, body)
    body = re.sub(r"^!\[[^\n]*\]\(figures/(.+)\.png\)\s*$",
                  lambda m: "\\begin{center}\n\\includegraphics[width=\\linewidth]{" +
                  m[1] + ".pdf}\n\\end{center}\n", body, flags=re.MULTILINE)
    flags = ["--from=markdown+raw_tex+tex_math_dollars", "--to=latex",
             "--top-level-division=chapter", "--wrap=none"]
    latex = subprocess.run([pandoc, *flags], input=body, encoding="utf-8", stdout=subprocess.PIPE,
                           check=True).stdout
    latex = latex.replace("≥", r"\ensuremath{\geq}").replace("≤", r"\ensuremath{\leq}")
    # Keep the explanation of the two panels on the same page as the vector figure.
    latex = re.sub(r"(\\begin\{center\}\s*\\includegraphics.+?\\end\{center\})\s*\n\s*\n([^\n]+)",
                   lambda m: "\\noindent\\begin{minipage}{\\linewidth}\n" + m[1] +
                   "\n{\\small " + m[2] + "\\par}\n\\end{minipage}\\par",latex,flags=re.DOTALL)
    # The Markdown title occupied h1. In book-like Pandoc output h2=section.
    date = "中文速读稿 · 2026 年 11 月 29 日" if chinese else "Research manuscript · 29 November 2026"
    if chinese:
        latex = latex.replace(r"\includegraphics[width=\linewidth]",r"\includegraphics[width=0.93\linewidth]")
    preamble = PREAMBLE
    if chinese:
        preamble = preamble.replace(r"\setlength{\parskip}{0.38em", r"\setlength{\parskip}{0.25em")
    else:
        preamble = preamble.replace("left=24mm,right=24mm,top=21mm,bottom=22mm",
                                    "left=23mm,right=23mm,top=20mm,bottom=20mm")
    printed_author = f"{{\\large {author}\\par}}\n\\vspace{{0.25em}}\n" if author else ""
    prepared = (preamble.replace("LANGUAGE", (CHINESE+"\n" if chinese else "") + r"\linespread{0.965}")
                .replace("pdfauthor={}", f"pdfauthor={{{author}}}").replace("BYLINE", printed_author)
                .replace("TITLESIZE","21.5" if chinese else "24").replace("TITLE",title).replace("EDITION",date))
    if "OpenAI Codex" not in body:
        if chinese:
            disclosure = ("\n\\section*{AI 使用说明}\n研究过程中使用了 OpenAI Codex 辅助文献检索、"
                          "推导、数学形式化及手稿撰写。本文所报告的验证范围见正文和配套验证记录。"
                          "此版本尚未列出投稿作者。\n")
        else:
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
    parser.add_argument("--lang", choices=["en","zh","both"], default="both")
    args = parser.parse_args()
    editions = ["en","zh"] if args.lang == "both" else [args.lang]
    for lang in editions:
        destination = ROOT / lang
        destination.mkdir(exist_ok=True)
        tex = destination / "paper.tex"
        tex.write_text(edition_source(lang,args.pandoc), encoding="utf-8")
        if not args.tex_only:
            with tempfile.TemporaryDirectory() as temporary:
                subprocess.run([args.tectonic,"--keep-logs","--outdir",temporary,tex.name],cwd=destination,check=True)
                shutil.copyfile(Path(temporary)/"paper.pdf", destination/"paper.pdf")


if __name__ == "__main__":
    main()
