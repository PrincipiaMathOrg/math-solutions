"""Generate the points of the first figure directly from the two floor sums."""
from math import isqrt, sqrt
def points(n):
    q=4*n-1
    m=n*n//q
    a=sum(isqrt((i+1)*q)+(1+isqrt(4*i*q+3*q-4))//2 for i in range(m))
    return (m*q+2*n-3*a)/(3*n)
def diagram():
    ans=[r'% Four residue classes, direct computation',
        r'\begin{center}\begin{tikzpicture}[x=0.319cm,y=5.7cm,font=\small]',
        r'\definecolor{plum}{HTML}{764775}\definecolor{rust}{HTML}{AF4819}']
    for x in [0,10,20,30,40]:
        ans.append(r'\draw[navy!14] '+f'({x},0)--({x},0.715);')
        ans.append(r'\node[anchor=north,text=navy] at '+f'({x},-0.01) '+'{$'+str(x*x)+'$};')
    for i,(c,lab) in enumerate(zip(('teal','navy','plum','rust'),('0','1/6','1/3','1/2'))):
        y=i/6
        ans.append(r'\draw['+c+'!60,densely dashed] '+f'(0,{y:.5f})--(40,{y:.5f});')
        ans.append(r'\node[anchor=east,text='+c+'] at '+f'(0,{y:.5f}) '+'{$'+lab+'$};')
        ans.append(r'\node[anchor=west,text='+c+'] at '+f'(40,{y:.5f}) '+'{$r='+str(i)+'$};')
        ans.append(r'\draw['+c+',only marks,mark=*,mark size=0.46pt] plot coordinates {')
        for n in range(4+i,1601,4):
            y=points(n)
            assert 0<y<0.72
            ans.append(f'({sqrt(n):.4f},{y:.6f})')
        ans.append('};')
    ans.append(r'\end{tikzpicture}\end{center}')
    ans.append(r'{\small The exact values of $(D/3-A)/n$ for $4\le n\le1600$. The horizontal axis labels $n$ on a square-root scale. Dashed lines give the four limiting slopes.}')
    return '\n'.join(ans)
if __name__=='__main__':
    print(diagram())
