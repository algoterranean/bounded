from pathlib import Path
import re,xml.sax.saxutils as xml
from reportlab.platypus import SimpleDocTemplate,Paragraph,Spacer,PageBreak,Table,TableStyle,KeepTogether
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.colors import HexColor,white
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.pagesizes import letter
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
p=Path(__file__).resolve().parent
src=(p/'ATG_Research_Retrospective.tex').read_text()
for name,fn in [('Body','DejaVuSerif.ttf'),('BodyBold','DejaVuSerif-Bold.ttf'),('Display','DejaVuSans.ttf'),('DisplayBold','DejaVuSans-Bold.ttf')]:
 pdfmetrics.registerFont(TTFont(name,'/usr/share/fonts/truetype/dejavu/'+fn))
pdfmetrics.registerFontFamily('Body',normal='Body',bold='BodyBold',italic='Body',boldItalic='BodyBold')
navy=HexColor('#17344F');teal=HexColor('#14777C'); muted=HexColor('#526577'); light=HexColor('#EEF5F6')
def sty(n,font,sz,lead,color=navy,**kw):return ParagraphStyle(n,fontName=font,fontSize=sz,leading=lead,textColor=color,**kw)
body=sty('body','Body',9.8,14,HexColor('#253443'),spaceAfter=7)
small=sty('small','Body',8.6,12,muted,spaceAfter=5)
title=sty('title','DisplayBold',29,35,spaceAfter=12)
head=sty('head','DisplayBold',22,26,spaceAfter=15)
sub=sty('sub','DisplayBold',13.4,17,spaceBefore=9,spaceAfter=5,keepWithNext=True)
grade=sty('grade','DisplayBold',8.4,11,teal,spaceAfter=6,keepWithNext=True)
kicker=sty('kicker','DisplayBold',10,14,teal,spaceAfter=12)
subtitle=sty('subtitle','Display',14,19,muted,spaceAfter=20)
def math(m):
 s=m.group(1)
 return (s.replace('\\ne',' ≠ ').replace('\\le',' ≤ ').replace('\\ge',' ≥ ').replace('\\alpha','α').replace('\\Sigma','Σ').replace('\\mathrm{NoRef}','NoRef').replace('^0','⁰').replace('^+','⁺').replace('_1','₁').replace('_2','₂').replace('^α','ᵅ').replace('_k','ₖ').replace('^k','ᵏ').replace('\\',''))
def clean(s):
 s=re.sub(r'\$(.*?)\$',math,s)
 s=s.replace('\\%','%').replace('\\quad',' ').replace('\\&','&').replace('\\enspace',' ')
 s=xml.escape(s)
 s=re.sub(r'\\textbf\{([^{}]+)\}',r'<b>\1</b>',s)
 s=re.sub(r'\\href\{([^{}]+)\}\{([^{}]+)\}',r'<a href="\1" color="#14777C"><u>\2</u></a>',s)
 return s
def par(s,style=body):return Paragraph(clean(s),style)
def box(s):
 t=Table([[par(s)]],colWidths=[480])
 t.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,-1),light),('BOX',(0,0),(-1,-1),.6,teal),('LEFTPADDING',(0,0),(-1,-1),12),('RIGHTPADDING',(0,0),(-1,-1),12),('TOPPADDING',(0,0),(-1,-1),9),('BOTTOMPADDING',(0,0),(-1,-1),5)]))
 return t
story=[Spacer(1,24),par('ATG RESEARCH PROGRAM   /   CYCLES 230–788',kicker),Paragraph('Bounded Arithmetic,<br/>SAT Independence, and<br/>Algebraic Tensor Geometry',title),par('Major advances, publication readiness, and research priorities',subtitle),par('Prepared for Patrick Sullivan   |   24 December 2026'),Spacer(1,9)]
pages=src.split('\\begin{document}')[1].split('\\newpage')
for i,pg in enumerate(pages):
 if i: story.append(PageBreak())
 if i==0:
  for line in pg.splitlines():
   line=line.strip()
   if line.startswith('\\textbf{Bottom line.}'):story.extend([box(line),Spacer(1,10)])
   elif line.startswith('\\section*{Executive'):story.append(par('Executive assessment',sub))
   elif line.startswith('The original objective') or line.startswith('\\textbf{Crucial') or line.startswith('\\textbf{Evidence'):story.append(par(line))
  continue
 if i==5:
  story.append(par('V. Research and publication plan',head))
  data=[[par('Allocation',kicker),par('Focus',kicker),par('Success criterion',kicker)],
        [par('65%',sub),par('Conventional independence: Z786, L771/L778/L785 and unrestricted WTS'),par('Remove an extra hypothesis or close a precise proof/model obstruction.')],
        [par('25%',sub),par('E316, ordered independence profiles and all-exponents transfer'),par('Self-contained manuscript and expert novelty/proof audit.')],
        [par('10%',sub),par('Conditional total-decision independence'),par('Compare assumptions and streamline a separate manuscript.')]]
  t=Table(data,colWidths=[75,215,190]);t.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,0),light),('LINEBELOW',(0,0),(-1,0),1,teal),('VALIGN',(0,0),(-1,-1),'TOP'),('ROWBACKGROUNDS',(0,1),(-1,-1),[white,light]),('LEFTPADDING',(0,0),(-1,-1),7),('RIGHTPADDING',(0,0),(-1,-1),7)]))
  story.extend([t,Spacer(1,10)])
 for ln in pg.splitlines():
  ln=ln.strip()
  if not ln:continue
  m=re.match(r'\\phead\{(.*)\}',ln)
  if m and i!=5:story.append(par(m.group(1),head));continue
  m=re.match(r'\\result\{(.*?)\}\{(.*)\}',ln)
  if m:story.append(par(m.group(1)+' '+m.group(2),sub));continue
  m=re.match(r'\\grade\{(.*?)\}\{(.*)\}',ln)
  if m:story.append(par('SIGNIFICANCE: '+m.group(1)+'   |   PUBLICATION: '+m.group(2),grade));continue
  m=re.match(r'\\labelled\{(.*?)\}\{(.*)\}',ln)
  if m:story.append(par('\\textbf{'+m.group(1)+'.} '+m.group(2)));continue
  if ln.startswith('\\textbf{Formulation robustness'):story.append(box(ln))
  elif ln.startswith('\\textbf{Manuscript') or ln.startswith('\\textbf{Possible') or ln.startswith('\\textbf{Final judgment'):story.append(par(ln))
  elif ln.startswith('\\section*{Selected'):story.append(par('Selected literature for novelty review',sub))
  elif ln.startswith('\\item '):story.append(par('• '+ln[6:],small))
def draw(c,d):
 w,h=letter
 c.setStrokeColor(teal);c.setLineWidth(.6);c.line(54,h-39,w-54,h-39)
 c.setFillColor(muted);c.setFont('Display',8);c.drawString(54,h-31,'ATG RESEARCH PROGRAM  /  RESEARCH RETROSPECTIVE');c.drawRightString(w-54,h-31,'24 DEC 2026')
 c.line(54,39,w-54,39);c.drawString(54,27,'Internal research assessment  |  Cycles 230–788');c.drawRightString(w-54,27,str(d.page))
doc=SimpleDocTemplate(str(p/'ATG_Research_Retrospective.pdf'),pagesize=letter,leftMargin=58,rightMargin=58,topMargin=54,bottomMargin=54,title='ATG Research Retrospective: Cycles 230–788',author='ATG Research Program')
doc.build(story,onFirstPage=draw,onLaterPages=draw)
