"""Map the proof reader to printed pages, checking LaTeX against PDF destinations."""
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess
import sys

paper = Path(__file__).resolve().parent
proofs = paper.parent / 'Pseudo-Proofs'
build = Path(sys.argv[1]) if len(sys.argv) > 1 else paper
aux = (build / 'main.aux').read_text(encoding='utf-8')
dests = subprocess.check_output(['pdfinfo', '-dests', build / 'main.pdf'], text=True)
physical = {name: int(page) for page, name in
            re.findall(r'(?m)^\s*(\d+)\s+\[.*?\]\s+"([^"]+)"', dests)}
labels = {}
for tag, num, page, dest in re.findall(
        r'(?m)^\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}\{.*?\}\{([^}]+)\}\{.*\}\}', aux):
    if physical.get(dest) != int(page):
        raise ValueError(f'Page mismatch at {tag} ({page} vs {physical.get(dest)})')
    labels[tag] = (num, int(page), dest)
bib = dict(re.findall(r'\\bibcite\{([^}]+)\}\{\{(\d+)\}', aux))
targets = defaultdict(list)
sources = {}
for path in sorted(proofs.rglob('*.md')):
    ids = re.findall(r'<a id="([^"]+)">', path.read_text(encoding='utf-8'))
    for anchor in ids:
        sources[anchor] = path.relative_to(proofs).as_posix()
        if '::ref::' in anchor:
            name = anchor.rsplit('::', 1)[1]
            targets[anchor].append(dict(label=f'Reference {bib[name]}', page=physical['cite.' + name]))
    if ids:
        if path.name == 'references.md':
            targets[path.name].append(dict(page=min(physical['cite.' + k] for k in bib)))
        else:
            sec = path.parent.name.split('_')[0] + path.stem.split('_')[0]
            num, page, _ = labels['sec:' + sec]
            targets[sources[ids[0]]].append(dict(label='Section ' + num, page=page))

prefixes = {'lem': 'Lemma', 'prop': 'Proposition', 'cor': 'Corollary',
            'thm': 'Theorem', 'def': 'Definition', 'as': 'Assumption'}
found = set()
for source in sorted((paper / 'sections').glob('*.tex')):
    text = source.read_text(encoding='utf-8')
    last = None
    for path, anchor, label in re.findall(
            r'(?m)^% PP Pseudo-Proofs/([^#]+)#([^\n]+)\n[^%]*?\\label\{([^}]+)\}', text):
        if sources.get(anchor) != path:
            raise ValueError(f'Unresolved source pointer {anchor} in {source.name}')
        num, page, dest = labels[label]
        prefix = label.split(':')[0]
        if prefix == 'eq':
            # The reader displays a local inequality inside its enclosing proof.
            if last is None or last.split('::')[0] != anchor.split('::')[0]:
                raise ValueError(f'No containing proof for {anchor}')
            targets[last].append(dict(label=f'({num})', page=page))
        elif prefix == 'proof':
            targets[anchor].append(dict(label='Proof', page=page))
        else:
            name = 'Section' if dest.startswith('section*') else prefixes[prefix]
            targets[anchor].append(dict(label=f'{name} {num}', page=page))
            last = anchor
        found.add(anchor)
missing = set(sources) - found - {k for k in sources if '::ref::' in k}
if missing:
    raise ValueError(f'No paper locations for {sorted(missing)}')
out = json.dumps(dict(offset=0, entries=targets), indent=2, ensure_ascii=False) + '\n'
(paper / 'pages.json').write_text(out, encoding='utf-8')
print(f'Linked {len(sources)} proof and reference anchors, {len(targets)} reader entries.')
