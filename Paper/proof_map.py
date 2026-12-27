"""Check the proof-to-chapter correspondence and emit the writing index."""
import argparse
from collections import Counter
from pathlib import Path
import re

from page_map import PAPER, PROOFS, POINTER

MAIN = '34_diameter/4_diameter::thm::main'
HEAD = re.compile(r'^\\section\{(.+?)\}\\label\{([^}]+)\}', re.M)
PART = re.compile(r'^\\part\{(.+?)\}|^\\input\{chapters/(\d+)-([^}]+)\}', re.M)


def graph():
    """Read item links, assigning local inequalities to their enclosing proofs."""
    modules, use, parent = {}, {}, {}
    for f in sorted(PROOFS.glob('[0-9]*/*.md')) + [PROOFS / 'references.md']:
        items = []
        blocks = re.split(r'<a id="([^"]+)"></a>', f.read_text(encoding='utf-8'))
        for key, body in zip(blocks[1::2], blocks[2::2]):
            if key.partition('::')[0] != f.relative_to(PROOFS).with_suffix('').as_posix():
                raise ValueError(f'Wrong module namespace at {key}')
            if key in use or key in parent:
                raise ValueError(f'Duplicate anchor {key}')
            if key.split('::')[1] in ('ineq', 'eq'):
                parent[key] = items[-1]
            else:
                use[key] = set()
                items.append(key)
            use[items[-1]].update(re.findall(r'\]\([^\s#)]*#([^\s)]+::[^\s)]+)\)', body))
        if not items:
            raise ValueError(f'No proof items in {f}')
        if f.name != 'references.md':
            modules[f.relative_to(PROOFS).as_posix()] = items
    for key, links in use.items():
        use[key] = {parent.get(x, x) for x in links} - {key}
        if use[key] - use.keys():
            raise ValueError(f'Unresolved dependencies of {key}: {use[key] - use.keys()}')
    seen = set()
    todo = [MAIN]
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo.extend(use[key])
    return modules, use, seen


def outline(modules):
    """Match each module to one or more real sections, apart from introductory statements."""
    layout = '\n'.join((PAPER / f).read_text(encoding='utf-8') for f in ('main.tex', 'extensions.tex'))
    parts, chapters, rows = [], [], []
    intro = {}
    locations = {}
    for part, number, slug in PART.findall(layout):
        if part:
            parts.append(part)
            continue
        chapter = int(number)
        if chapter != len(chapters) + 1:
            raise ValueError(f'Out-of-order chapter {number}')
        tex = f'chapters/{number}-{slug}.tex'
        text = (PAPER / tex).read_text(encoding='utf-8')
        title = re.search(r'\\chapter\{([^}]+)\}', text)[1]
        chapters.append((tex, title, len(parts)))
        pointers = POINTER.findall(text)
        if len(pointers) != text.count('% PP ') or '% Plan ' in text:
            raise ValueError(f'Unresolved source marker in {tex}')
        for path, anchor, label in pointers:
            if label in locations:
                raise ValueError(f'Duplicate source label {label}')
            at = text.index(r'\label{' + label + '}')
            line = text.count('\n', 0, at) + 1
            locations[label] = (path, anchor, f'{tex}#L{line}')
        if chapter == 1:
            intro = {k: p for p, k, _ in pointers}
            continue
        headers = list(HEAD.finditer(text))
        for j, h in enumerate(headers):
            end = headers[j+1].start() if j+1 < len(headers) else len(text)
            links = POINTER.findall(text[h.end():end])
            path, = {p for p, _, _ in links}
            ids = {a for _, a, _ in links if a in modules[path]}
            if not ids:
                raise ValueError(f'No mathematical items in {tex} section {j + 1}')
            line = text[:h.start()].count('\n') + 1
            rows.append((chapter, j + 1, line, h[1], path, ids))
    # A hypothesis stated only in the introduction belongs to its source section.
    # A deferred result is counted at the proof, even if it has two pointers.
    for k, path in intro.items():
        matches = [r for r in rows if r[4] == path]
        if k not in modules[path] or not matches:
            raise ValueError(f'Unresolved introductory item {k}')
        if not any(k in r[5] for r in matches):
            if len(matches) != 1 or '::as::' not in k:
                raise ValueError(f'No proof section for {k}')
            matches[0][5].add(k)
    return parts, chapters, rows, locations


def render():
    modules, deps, used = graph()
    parts, chapters, rows, locations = outline(modules)
    owners = {}
    results = []
    for title, statement, proof in (
            ('主定理', 'thm:uniform', 'proof:uniform'),
            ('中间界', 'thm:diameter', 'proof:diameter'),
            ('初步界', 'prop:preliminary', 'proof:preliminary')):
        path, key, start = locations[statement]
        path2, key2, end = locations[proof]
        if (path, key) != (path2, key2) or key not in modules[path]:
            raise ValueError(f'Different statement and proof sources for {statement}')
        if statement == 'thm:uniform' and key != MAIN:
            raise ValueError('Unexpected main theorem')
        code = '·'.join(x.split('_')[0] for x in path.split('/'))
        results.append(f'| {title} | [陈述]({start}) | [证明]({end}) '
                       f'| [{code}](../Pseudo-Proofs/{path}#{key}) |')
    nsections = Counter(row[4] for row in rows)
    lengths = Counter(row[0] for row in rows)
    if set(nsections) != set(modules):
        raise ValueError(f'Unassigned modules: {set(modules) - nsections.keys()}')
    for ch, j, _, _, path, ids in rows:
        for key in ids:
            if key in owners:
                raise ValueError(f'Duplicate assignment for {key}')
            owners[key] = (ch, j)
    missing = {k for keys in modules.values() for k in keys} - owners.keys()
    if missing:
        raise ValueError(f'Unassigned items: {missing}')
    needed_items = used & owners.keys()
    needed_modules = {k.split('::')[0] for k in needed_items}
    out = [
        '# PP 与论文逐节对照',
        '',
        '[结构与审读计划](WRITING-PLAN.md) · [LaTeX 入口](main.tex) · [PP 阅读器](../Pseudo-Proofs/dependencies.html)',
        '',
        f'从 [PP 34·4](../Pseudo-Proofs/34_diameter/4_diameter.md#{MAIN}) 回溯，'
        f'{len(modules)} 个编号文件中用到 {len(needed_modules)} 个，'
        f'{len(owners)} 个数学条目中用到 {len(needed_items)} 个。文献与证明内的公式不单列。',
        '',
        '| 结果 | 陈述位置 | 证明位置 | PP |',
        '| --- | --- | --- | --- |',
        *results,
        '',
        '下表按正文次序排列，三项直径界按证明所在节计。[第 1 章](chapters/01-introduction.tex)陈述主定理和中间界。'
        '新主定理的证明在 §37.4 结束。PP 14·1 分在 §7.6 和 §15.1。',
        '',
        '章节链接定位 TeX。分数为主定理所用条目数与该节条目总数。末列列出这些条目直接引用的其他论文章号。'
        '只有部分条目被引用时，表后列出具体条目。',
        '',
        ' · '.join(f'[第 {i} 编](#part-{i})' for i in range(1, len(parts)+1)),
        '',
    ]
    partial = []
    prev_part = prev_ch = 0
    for ch, j, line, title, path, ids in rows:
        tex, name, part = chapters[ch-1]
        if part != prev_part:
            out += [f'<a id="part-{part}"></a>', '', f'## {part}　{parts[part-1]}', '']
            prev_part = part
        if ch != prev_ch:
            out += [f'### [{ch}　{name}]({tex})', '',
                    '| 论文章节 | PP | 采用 / 全部 | 直接前章 |',
                    '| --- | --- | ---: | --- |']
            prev_ch = ch
        needed = used & ids
        upstream = {owners[d][0] for k in needed for d in deps[k] if d in owners} - {ch}
        if any(c > ch for c in upstream):
            raise ValueError(f'Forward chapter reference at {ch}.{j}')
        direct = '、'.join(map(str, sorted(upstream))) or '–'
        code = '·'.join(x.split('_')[0] for x in path.split('/'))
        out.append(f'| [{ch}.{j}　{title}]({tex}#L{line}) | [{code}](../Pseudo-Proofs/{path}) '
                   f'| {len(needed)} / {len(ids)} | {direct} |')
        if 0 < len(needed) < len(ids):
            links = '、'.join(
                f'[`{k.split("::")[-1]}`](../Pseudo-Proofs/{path}#{k})'
                for k in modules[path] if k in needed
            )
            partial.append(f'- §{ch}.{j}（PP {code}）　{links}')
        if j == lengths[ch]:
            out.append('')
    out += ['## 只用到部分条目的小节', '', *partial, '']
    return '\n'.join(out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Report a stale index without writing it')
    args = parser.parse_args()
    target = PAPER / 'PROOF-MAP.md'
    result = render()
    if args.check:
        if target.read_text(encoding='utf-8') != result:
            raise SystemExit('Stale proof index. Run python3 proof_map.py to refresh it.')
        print('Proof index is current.')
    else:
        target.write_text(result, encoding='utf-8')
