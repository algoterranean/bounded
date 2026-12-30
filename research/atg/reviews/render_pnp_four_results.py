"""Render the four-family P versus NP Markdown record as a self-contained PDF."""
from pathlib import Path
import re
from html import escape
from reportlab.lib import colors
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, PageBreak

HERE=Path(__file__).resolve().parent
SRC=HERE/"2026-12-29_PNP_FOUR_RESULTS_REPORT.md"
OUT=HERE/"2026-12-29_PNP_FOUR_RESULTS_REPORT.pdf"
FONTS=Path("/usr/share/fonts/truetype/dejavu")
for name, file in [("DV","DejaVuSans.ttf"),("DV-B","DejaVuSans-Bold.ttf"),
                   ("DV-I","DejaVuSans-Oblique.ttf"),("DV-BI","DejaVuSans-BoldOblique.ttf")]:
    pdfmetrics.registerFont(TTFont(name,str(FONTS/file)))
pdfmetrics.registerFontFamily("DV",normal="DV",bold="DV-B",italic="DV-I",boldItalic="DV-BI")
navy=colors.HexColor("#173450"); muted=colors.HexColor("#55687D")
ink=colors.HexColor("#202932"); blue=colors.HexColor("#245C86")
rule=colors.HexColor("#D8E3EA")
styles={
    "title": ParagraphStyle("title",fontName="DV-B",fontSize=24,leading=29,textColor=navy,spaceAfter=12),
    "h2": ParagraphStyle("h2",fontName="DV-B",fontSize=17.5,leading=22,textColor=navy,spaceAfter=13),
    "body": ParagraphStyle("body",fontName="DV",fontSize=10,leading=13.2,textColor=ink,spaceAfter=6,allowWidows=0,allowOrphans=0),
    "formula": ParagraphStyle("formula",fontName="DV-B",fontSize=10.9,leading=16,textColor=navy,leftIndent=12,rightIndent=10,spaceBefore=3,spaceAfter=10,backColor=colors.HexColor("#EEF4F8"),borderPadding=8),
    "small": ParagraphStyle("small",fontName="DV",fontSize=8.7,leading=11.5,textColor=muted,spaceAfter=5),
}
def markup(text):
    # Store links before escaping and substitute back after basic Markdown marks.
    links=[]
    def link(m):
        label,url=m.groups()
        i=len(links)
        links.append(f'<link href="{escape(url,quote=True)}" color="#245C86"><u>{escape(label)}</u></link>')
        return f"LINKTOKEN{i}END"
    text=re.sub(r'\[([^\]]+)\]\((https?://[^)]+)\)',link,text)
    text=escape(text)
    text=re.sub(r'\*\*(.+?)\*\*',r'<b>\1</b>',text)
    text=re.sub(r'\*(.+?)\*',r'<i>\1</i>',text)
    for i,L in enumerate(links): text=text.replace(f"LINKTOKEN{i}END",L)
    return text
story=[]
for line in SRC.read_text().splitlines():
    line=line.strip()
    if not line: continue
    if line=="---":
        story.append(PageBreak()); continue
    if line.startswith("# "):
        story.append(Paragraph(markup(line[2:]),styles["title"])); continue
    if line.startswith("## "):
        story.append(Paragraph(markup(line[3:]),styles["h2"]));continue
    if line.startswith("> "):
        story.append(Paragraph(markup(line[2:]),styles["formula"]));continue
    compact=line.startswith("**Primary references:**") or line.startswith("**Repository evidence:**") or line.startswith("Prepared for")
    story.append(Paragraph(markup(line),styles["small" if compact else "body"]))
def chrome(c,doc):
    width,height=letter
    c.setStrokeColor(rule); c.line(46,height-40,width-46,height-40)
    c.setFillColor(muted); c.setFont("DV-B",8)
    c.drawString(46,height-29,"BOUNDED ARITHMETIC  /  RESEARCH FINDINGS")
    c.setFont("DV",8.2); c.drawRightString(width-46,height-29,"29 DEC 2026")
    c.line(46,39,width-46,39)
    c.drawString(46,25,"Private research record • Patrick Sullivan")
    c.drawRightString(width-46,25,str(doc.page))
doc=SimpleDocTemplate(str(OUT),pagesize=letter,leftMargin=48,rightMargin=48,topMargin=54,bottomMargin=55,
    title="P versus NP independence in weak axiomatic systems — December 29, 2026",author="Patrick Sullivan")
doc.build(story,onFirstPage=chrome,onLaterPages=chrome)
print(OUT)
