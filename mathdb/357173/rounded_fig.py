"""Generate the phase comparison in Rounded.pdf using exact residues."""
from math import isqrt


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x)+1))


def diagram(n=50_000):
    radius = isqrt(2*n)
    nums = range(2*n-radius, 2*n+radius+1)
    lines = [r'\begin{center}\begin{tikzpicture}[x=11cm,y=0.95cm,font=\small]',
             r'\foreach \k/\t in {0/0,1/{1/4},2/{1/2},3/{3/4},4/1}{',
             r'\draw[navy!22] (\k/4,-.08)--(\k/4,1.45);',
             r'\node[below,text=navy] at (\k/4,-.08) {$\t$};}']
    for y, label, keep, color in [(1.2, 'Integers', lambda p: True, 'navy'),
                                  (.3, 'Primes', prime, 'teal')]:
        lines.append(rf'\node[anchor=east,text={color}] at (-.018,{y}) {{{label}}};')
        lines.append(rf'\draw[navy!28] (0,{y})--(1,{y});')
        phases = sorted((n*n % p)/p for p in nums if keep(p))
        for u in phases:
            lines.append(rf'\draw[{color},line width=.48pt] ({u:.7f},{y-.17:.2f})--++(0,.34);')
    return '\n'.join(lines+[r'\end{tikzpicture}\end{center}'])


if __name__ == '__main__':
    print(diagram())
