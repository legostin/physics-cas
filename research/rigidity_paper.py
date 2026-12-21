# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf==6.21.4", "reportlab==4.4.10"]
# ///
"""Typeset the trusted Markdown proof with Tectonic and add running furniture."""

import re
import subprocess
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import urljoin

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "research/002b-local-rigidity.md"
OUTPUT = ROOT / "output/pdf/planar-magnetic-rigidity.pdf"
URL = "https://github.com/legostin/physics-cas/blob/main/research/"
TITLE = "A local rigidity argument for quadratic integrals in a planar magnetic field"
PREAMBLE = r"""
\documentclass[11pt,a4paper]{article}
\usepackage[margin=23mm,top=24mm,bottom=24mm]{geometry}
\usepackage{amsmath,amssymb,xcolor}
\definecolor{ink}{HTML}{152B3C}
\definecolor{teal}{HTML}{006C67}
\usepackage[colorlinks=true,urlcolor=teal]{hyperref}
\pagestyle{empty}
\setlength{\parindent}{0pt}
\setlength{\parskip}{3.5pt}
\setlength{\abovedisplayskip}{6pt}
\setlength{\belowdisplayskip}{6pt}
\setlength{\abovedisplayshortskip}{4pt}
\setlength{\belowdisplayshortskip}{4pt}
\setlength{\emergencystretch}{2em}
\begin{document}
\color{ink}
\raggedbottom
"""


def latex():
    """Convert this note's paragraphs and AMS math, with explicit page boundaries."""
    blocks = [PREAMBLE]
    for paragraph in SOURCE.read_text().strip().split("\n\n"):
        if paragraph.startswith("# "):
            blocks.append(r"{\LARGE\bfseries " + TITLE + r"\par}\medskip")
            continue
        if paragraph.startswith(("We may arrange", "We use a simple cancellation", "## 3.")):
            blocks.append(r"\newpage")
        if paragraph.startswith("##"):
            text = paragraph.split(" ", 1)[1]
            blocks.append(r"\medskip{\large\bfseries\color{teal} " + text + r"\par}\smallskip")
            continue
        if paragraph.startswith("$$"):
            blocks.append(r"\begin{equation*}" + paragraph.strip("$") + r"\end{equation*}")
            continue

        def link(m):
            target = urljoin(URL, m[2]).replace("#", r"\#").replace("_", r"\_")
            return r"\href{" + target + "}{" + m[1].replace("*", "") + "}"

        paragraph = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", link, paragraph)
        paragraph = re.sub(r"\*\*(.+?)\*\*", r"\\textbf{\1}", paragraph)
        blocks.append(paragraph)
    blocks.append(r"\end{document}")
    return "\n\n".join(blocks)


def frame(width, height, number, total):
    stream = BytesIO()
    canvas = Canvas(stream, pagesize=(width, height), invariant=1)
    left, right = 65, width - 65
    canvas.setLineWidth(0.6)
    canvas.setStrokeColor(HexColor("#98BABD"))
    canvas.line(left, height - 49, right, height - 49)
    canvas.line(left, 47, right, 47)
    canvas.setFillColor(HexColor("#006C67"))
    canvas.setFont("Helvetica-Bold", 9)
    canvas.drawString(left, height - 39, "PHYSICS CAS    /    RESEARCH NOTE 002B")
    canvas.drawRightString(right, height - 39, "MATHEMATICAL PHYSICS")
    canvas.setFillColor(HexColor("#37566A"))
    canvas.setFont("Helvetica", 9)
    canvas.drawString(
        left, 31, "Draft for independent review     /     github.com/legostin/physics-cas"
    )
    canvas.drawRightString(right, 31, f"{number}   /   {total}")
    canvas.save()
    stream.seek(0)
    return PdfReader(stream).pages[0]


def build():
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as temp:
        work = Path(temp)
        (work / "proof.tex").write_text(latex())
        subprocess.run(["tectonic", "proof.tex"], cwd=work, check=True)
        src = PdfReader(work / "proof.pdf")
        writer = PdfWriter()
        writer.add_metadata(
            {"/Title": TITLE, "/Author": "Physics CAS", "/Subject": "Research note 002B"}
        )
        for i, page in enumerate(src.pages, 1):
            page.merge_page(
                frame(float(page.mediabox.width), float(page.mediabox.height), i, len(src.pages))
            )
            writer.add_page(page)
        writer.write(OUTPUT)
    print(OUTPUT)


if __name__ == "__main__":
    build()
