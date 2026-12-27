"""Locate every proof module in a separate GI-style reading copy."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess

PAPER = Path(__file__).resolve().parent
PROOFS = PAPER.parent / 'Pseudo-Proofs'
POINTER = re.compile(
    r'^% PP Pseudo-Proofs/([^#\n]+)#([^\n]+)\n[^%]*?\\label\{([^}]+)\}', re.M)
SECTION = re.compile(r'^\\section\{.+\}\\label\{([^}]+)\}', re.M)
PREFIX = {'lem': 'Lemma', 'prop': 'Proposition', 'cor': 'Corollary',
          'thm': 'Theorem', 'def': 'Definition', 'as': 'Assumption'}


def locations(pdf):
    """Check printed pages against physical destinations, including front matter."""
    aux = pdf.with_suffix('.aux').read_text(encoding='utf-8')
    dests = subprocess.check_output(['pdfinfo', '-dests', pdf], text=True)
    physical = {name: int(page) for page, name in
                re.findall(r'(?m)^\s*(\d+)\s+\[.*?\]\s+"([^"]+)"', dests)}
    offset = physical['page.1'] - 1
    if not offset or physical['chapter.1'] != offset + 1:
        raise ValueError('Expected a report with separate front matter')
    labels = {}
    for line in aux.splitlines():
        if not line.startswith(r'\newlabel{'):
            continue
        m = re.fullmatch(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{([^}]+)\}\{.*\}\{([^}]+)\}\{.*\}\}', line)
        if not m:
            raise ValueError(f'Cannot parse {line}')
        tag, num, page, dest = m.groups()
        if tag in labels:
            raise ValueError(f'Duplicate label {tag}')
        expected = physical['page.' + page]
        if physical[dest] != expected or (page.isdecimal() and expected != int(page) + offset):
            raise ValueError(f'Page mismatch at {tag} ({page} vs {physical[dest]})')
        if page.isdecimal():
            labels[tag] = (num, int(page), dest)
    bib = dict(re.findall(r'(?m)^\\bibcite\{([^}]+)\}\{\{(\d+)\}', aux))
    citations = {key: dict(label=f'Reference {n}', page=physical['cite.' + key] - offset)
                 for key, n in bib.items()}
    return labels, citations, offset


def make_map(pdf):
    labels, citations, offset = locations(pdf)
    targets = defaultdict(list)
    sources = {}
    parent = {}
    for path in sorted(PROOFS.rglob('*.md')):
        enclosing = None
        for anchor in re.findall(r'<a id="([^"]+)">', path.read_text(encoding='utf-8')):
            if anchor in sources:
                raise ValueError(f'Duplicate proof anchor {anchor}')
            sources[anchor] = path.relative_to(PROOFS).as_posix()
            kind, key = anchor.split('::')[-2:]
            if kind == 'ref':
                targets[anchor].append(citations[key])
            elif kind in ('eq', 'ineq'):
                if not enclosing:
                    raise ValueError(f'No enclosing item for {anchor}')
                parent[anchor] = enclosing
            else:
                enclosing = anchor
    targets['references.md'].append(dict(page=min(x['page'] for x in citations.values())))
    found = set()
    for source in sorted((PAPER / 'chapters').glob('*.tex')):
        text = source.read_text(encoding='utf-8')
        pointers = POINTER.findall(text)
        if len(pointers) != text.count('% PP '):
            raise ValueError(f'Unlabelled pointer in {source.name}')
        for path, anchor, label in pointers:
            if sources.get(anchor) != path:
                raise ValueError(f'Unresolved source pointer {anchor} in {source.name}')
            num, page, dest = labels[label]
            prefix = label.partition(':')[0]
            if prefix == 'eq':
                targets[parent[anchor]].append(dict(label=f'({num})', page=page))
            elif prefix == 'proof':
                targets[anchor].append(dict(label='Proof', page=page))
            else:
                # The intermediate theorem was demoted to a proposition.
                # Existing label names remain fixed, so read the printed kind.
                block = text[:text.index(r'\label{' + label + '}')].splitlines()[-1]
                env = re.search(r'\\begin\{(maintheorem|theorem|lemma|corollary|proposition|definition|assumption)\}', block)
                if dest.startswith('section*'):
                    name = 'Section'
                elif env:
                    name = env[1].replace('maintheorem', 'theorem').capitalize()
                else:
                    name = PREFIX[prefix]
                targets[anchor].append(dict(label=f'{name} {num}', page=page))
            found.add(anchor)
        # The introduction collects statements from several files. A proof
        # section instead has one source, which can span several sections.
        sections = SECTION.split(text)
        if source.name.startswith('01-'):
            continue
        for tag, body in zip(sections[1::2], sections[2::2]):
            paths = {path for path, _, _ in POINTER.findall(body)}
            if len(paths) == 1:
                num, page, _ = labels[tag]
                targets[paths.pop()].append(dict(label=f'Section {num}', page=page))
    drafted = {sources[k] for k in found}
    missing = {k for k, path in sources.items()
               if k not in found and '::ref::' not in k}
    if missing or drafted - targets.keys():
        raise ValueError(f'Missing paper locations: {sorted(missing | (drafted - targets.keys()))}')
    if any(v['page'] < 1 for entries in targets.values() for v in entries):
        raise ValueError('A proof location is outside the numbered body')
    print(f'Checked {len(labels)} labels, {len(drafted)} proof modules, '
          f'{len(found)} mathematical and equation anchors, {offset} pages before the body.')
    print(f'Linked {len(targets)} reader entries to {sum(map(len, targets.values()))} locations.')
    return dict(offset=offset, entries=targets)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path, help='Directory containing the PDF and its .aux')
    parser.add_argument('--job', default='main', help='LaTeX job name')
    args = parser.parse_args()
    out = args.build / 'pages.json'
    if out.resolve() == (PAPER / 'pages.json').resolve():
        parser.error('Use a separate build directory to preserve the published page map.')
    result = make_map(args.build / (args.job + '.pdf'))
    out.write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
