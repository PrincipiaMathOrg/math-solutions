"""TikZ from exact integers for the opening figure in Quarters."""
from check_quarters import central_moment, factors
n = 105
t = central_moment(n, factors(n))
print(r'\begin{center}\begin{tikzpicture}[x=0.135cm,y=0.20cm]')
print(r'\fill[teal!6] (0,-10.5) rectangle (105,10.5);')
for a in (-8, -4, 0, 4, 8):
    print(r'\draw[navy!16] (0,%d)--(105,%d);'%(a,a))
    print(r'\node[anchor=east,font=\sffamily\footnotesize,text=navy] at (0,%d) {%d};'%(a,a))
for a in (0, 21, 42, 63, 84, 105):
    print(r'\node[anchor=north,font=\sffamily\footnotesize,text=navy] at (%d,-10.5) {%d};'%(a,a))
for a in range(n):
    print(r'\draw[teal,line width=0.78pt] (%d,%.6f)--(%d,%.6f);'
          %(a,t[a]/(2*n),a+1,t[a]/(2*n)+1))
    if t[a+1] != t[a]+2*n:
        print(r'\draw[navy!65,line width=0.60pt,densely dashed] (%d,%.6f)--(%d,%.6f);'
              %(a+1,t[a]/(2*n)+1,a+1,t[a+1]/(2*n)))
if max(t)/(2*n)+1>10.5 or min(t)/(2*n)<-10.5:raise ArithmeticError('scale')
print(r'\fill[navy] (0,%.6f) circle (2pt);'%(t[0]/(2*n)))
print(r'\end{tikzpicture}\end{center}')
