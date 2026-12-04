# Split an agda --latex output at "%split:NAME" markers into code/NAME.tex.
# Each part runs from its marker to the next one; "%split:end" ends the last part.
import sys, re
src = open(sys.argv[1]).read()
parts = re.split(r'^%split:(\S+)\n', src, flags=re.M)
for name, body in zip(parts[1::2], parts[2::2]):
    if name != 'end':
        open(f'code/{name}.tex', 'w').write(body)
