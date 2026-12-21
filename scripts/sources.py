"""Generate the public theorem audit or assemble the single-file edition."""
from pathlib import Path
import re, sys
base = Path(__file__).resolve().parents[1]
modules = re.findall(r'^import MichieKing\.(\w+)$', (base/'MichieKing.lean').read_text(), re.M)
assert set(modules) == {x.stem for x in (base/'MichieKing').glob('*.lean')}
imports, pieces, exported, counts = set(), [], [], []
for mod in modules:
    text = (base/'MichieKing'/f'{mod}.lean').read_text()
    stack, body, names = [], [], []
    clean = re.sub(r"/-.*?-/", lambda m: "\n"*m.group().count("\n"), text, flags=re.S)
    for line, code in zip(text.split("\n"),clean.split("\n"),strict=True):
        if line.startswith('import '):
            if not line.startswith('import MichieKing.'):
                imports.add(line)
            else:
                assert modules.index(line.split('.')[-1]) < modules.index(mod)
            continue
        body.append(line)
        line = code
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        elif re.match(r'^(?:noncomputable )?section\b', line):
            stack.append('')
        elif re.match(r'^end(?: |$)',line):
            stack.pop()
        match = re.match(r'^(?:@\[.*?\]\s*)?(?:theorem|lemma)\s+([^\s(:{]+)',line)
        if match:
            name = '.'.join([x for x in stack if x]+[match.group(1)])
            assert name.startswith('MichieKing.'), name
            names.append(name)
    assert not any(stack), stack
    exported.extend(names)
    counts.append((mod,len(names)))
    pieces.append(f'/- {mod}.lean -/\nsection\n'+'\n'.join(body).strip()+'\n'+'end\n'*(len(stack)+1))
assert len(exported) == len(set(exported))
audit = 'import MichieKing\n\n'+''.join('#print axioms '+t+'\n' for t in exported)
if sys.argv[1] == 'audit':
    (base/'Audit.lean').write_text(audit)
    print(counts, len(exported))
elif sys.argv[1] == 'single':
    print('\n'.join(sorted(imports))+'\n')
    print('/-!\n# The planar Michie–King evolution below critical mass\n\nSingle-file Lean companion to the December 2026 manuscript by Robert Stańczy and\nDorota Bors. Lean 4.24.0 with mathlib v4.24.0.\n\nThis is a partial formalization. The construction of approximate PDE solutions,\ncompactness, spatial estimates and variational testing are among the analytic\ninputs to the conditional theorems below.\n-/\n')
    print('\n'.join(pieces),end='')
elif sys.argv[1] == 'check':
    if (base/'Audit.lean').read_text() != audit:
        sys.exit('Outdated Audit.lean. Run python3 scripts/sources.py audit')
    for f in [base/'MichieKing.lean',*(base/'MichieKing').glob('*.lean')]:
        if re.search(r'\b(sorry|admit|axiom|native_decide|implemented_by)\b',f.read_text()):
            sys.exit('Forbidden token in '+str(f))
    log = Path(sys.argv[2]).read_text()
    rows = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    if sorted(x for x,_ in rows)!=sorted(exported):
        sys.exit('Audit entries do not match exported theorem names')
    used = {a.strip() for _,xs in rows for a in xs.split(',') if a.strip()}
    if not used.issubset({'propext','Classical.choice','Quot.sound'}):
        sys.exit('Unexpected axioms '+str(used))
    print(f'PASS. {len(modules)} modules, {len(exported)} public theorems and lemmas.')
    print('Dependencies found by #print axioms: '+', '.join(sorted(used)))
else:
    sys.exit('Usage: python3 scripts/sources.py audit | single | check LOG')
