# Post-process latex/Second2Prod.tex and latex/Second2Hom.tex into
# code/2prod.tex and code/2hom.tex: keep the visible blocks, drop the
# eta-equality line of 2Mon and the implicit {T ◃ N} pattern of ⟦_⟧→²ᶜ.
import re
def visible(f):
    s = open(f).read()
    return [b for h, b in re.findall(r'\\begin\{code\}(\[hide\])?%\n(.*?)\\end\{code\}', s, re.S) if not h]
J = ('\\AgdaSymbol{\\{}\\AgdaBound{T}\\AgdaSpace{}%\n'
     '\\AgdaOperator{\\AgdaInductiveConstructor{◃}}\\AgdaSpace{}%\n'
     '\\AgdaBound{N}\\AgdaSymbol{\\}}\\AgdaSpace{}%\n')
for src, dst in [('latex/Second2Prod.tex', 'code/2prod.tex'), ('latex/Second2Hom.tex', 'code/2hom.tex')]:
    out = ''.join('\\begin{code}%\n' + b + '\\end{code}\n' for b in visible(src))
    if dst == 'code/2hom.tex':
        assert out.count(J) == 1, 'pattern not found'
        out = out.replace(J, '')
    else:
        lines = out.split('\n')
        [k] = [k for k, l in enumerate(lines) if 'eta-equality' in l]
        j = k
        while j > 0 and lines[j-1].startswith('\\>') and 'Agda' not in lines[j-1]:
            j -= 1
        assert lines[k+1] == '\\\\' and lines[k+2] == '%', lines[k+1:k+3]
        del lines[j:k+3]
        out = '\n'.join(lines)
    open(dst, 'w').write(out)
