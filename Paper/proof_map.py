"""Check the proof-to-chapter correspondence and emit the writing index."""
import argparse
from collections import Counter
import re

from page_map import PAPER, PROOFS, POINTER

MAIN = '22_diameter/5_uniform::thm::main'
ALTERNATING = '5_diameter/1_bounds::prop::alternating'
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
    """Match each proof file to its section and each deferred statement to its proof."""
    layout = '\n'.join((PAPER / f).read_text(encoding='utf-8') for f in ('main.tex', 'extensions.tex'))
    parts, chapters, rows = [], [], []
    intro = set()
    order = {}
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
            if path not in modules or anchor.split('::')[0] + '.md' != path:
                raise ValueError(f'Inconsistent source path for {anchor} in {tex}')
            if anchor not in modules[path] and anchor.split('::')[1] not in ('eq', 'ineq'):
                raise ValueError(f'Unknown proof source {anchor} in {tex}')
            if label in locations:
                raise ValueError(f'Duplicate source label {label}')
            at = text.index(r'\label{' + label + '}')
            line = text.count('\n', 0, at) + 1
            locations[label] = (path, anchor, f'{tex}#L{line}')
        if chapter == 1:
            intro = {k for _, k, _ in pointers}
            if len(pointers) != 2 or intro != {MAIN, ALTERNATING}:
                raise ValueError('Expected Proposition 1 and Theorem 1 in Chapter 1')
            continue
        headers = list(HEAD.finditer(text))
        for j, h in enumerate(headers):
            end = headers[j+1].start() if j+1 < len(headers) else len(text)
            links = POINTER.findall(text[h.end():end])
            if len({p for p, _, _ in links}) != 1:
                raise ValueError(f'Expected one source in {tex} section {j + 1}')
            path, = {p for p, _, _ in links}
            for _, key, _ in links:
                if key in modules[path]:
                    if key in order:
                        raise ValueError(f'Duplicate source assignment for {key}')
                    order[key] = len(order)
            ids = {a for _, a, _ in links if a in modules[path]}
            if not ids:
                raise ValueError(f'No mathematical items in {tex} section {j + 1}')
            line = text[:h.start()].count('\n') + 1
            rows.append((chapter, j + 1, line, h[1], path, ids))
    if set(order) != {k for items in modules.values() for k in items}:
        raise ValueError('The sections do not cover all source items')
    return parts, chapters, rows, locations, order


def render():
    modules, deps, used = graph()
    parts, chapters, rows, locations, order = outline(modules)
    for key, position in order.items():
        for dep in deps[key]:
            if dep in order and order[dep] >= position:
                raise ValueError(f'Forward dependency of {key} on {dep}')
    owners = {}
    results = []
    for title, expected, statement, proof in (
            ('交错群命题', ALTERNATING, 'prop:alternating', 'proof:alternating'),
            ('主定理', MAIN, 'thm:uniform', 'proof:uniform')):
        path, key, start = locations[statement]
        path2, key2, end = locations[proof]
        if (path, key) != (path2, key2) or key not in modules[path]:
            raise ValueError(f'Different statement and proof sources for {statement}')
        if key != expected:
            raise ValueError(f'Unexpected source for {statement}')
        code = '·'.join(x.split('_')[0] for x in path.split('/'))
        results.append(f'| {title} | [陈述]({start}) | [证明]({end}) '
                       f'| [{code}](../Pseudo-Proofs/{path}#{key}) |')
    nsections = Counter(row[4] for row in rows)
    lengths = Counter(row[0] for row in rows)
    if nsections != Counter({path: 1 for path in modules}):
        raise ValueError('Each numbered proof file must correspond to exactly one section')
    for ch, j, _, _, path, ids in rows:
        for key in ids:
            owners[key] = (ch, j)
    needed_items = used & owners.keys()
    needed_modules = {k.split('::')[0] for k in needed_items}
    out = [
        '# PP 与论文逐节对照',
        '',
        '[结构与审读记录](WRITING-PLAN.md) · [论文入口](main.tex) · [证明源](../Pseudo-Proofs/README.md)',
        '',
        f'从 [PP 22·5](../Pseudo-Proofs/22_diameter/5_uniform.md#{MAIN}) 回溯，'
        f'{len(modules)} 个编号文件中用到 {len(needed_modules)} 个，'
        f'{len(owners)} 个数学条目中用到 {len(needed_items)} 个。文献与证明内的公式不单列。',
        '',
        '| 结果 | 陈述位置 | 证明位置 | PP |',
        '| --- | --- | --- | --- |',
        *results,
        '',
        '第 1 章先列 Thomas 和 Eberhard 的交错群命题，再陈述主定理。正文将有限单群分类作为已知定理使用，[Lean 声明](verification.tex)保留分类前提。两项结果各在证明所在节计一次。'
        '交错群命题的推导见 §6.1，主定理的证明在 §25.5 结束。',
        '',
        '第 2–25 章的每一节对应一个编号文件。章节链接定位 TeX 源码。'
        '末列列出该节条目在证明源中直接引用的其他论文章号，同章引用从略。',
        '',
        ' · '.join(f'[第 {i} 编](#part-{i})' for i in range(1, len(parts)+1)),
        '',
    ]
    prev_part = prev_ch = 0
    for ch, j, line, title, path, ids in rows:
        tex, name, part = chapters[ch-1]
        if part != prev_part:
            out += [f'<a id="part-{part}"></a>', '', f'## {part}　{parts[part-1]}', '']
            prev_part = part
        if ch != prev_ch:
            out += [f'### [{ch}　{name}]({tex})', '',
                    '| 论文章节 | PP | 条目数 | 直接引用的前章 |',
                    '| --- | --- | ---: | --- |']
            prev_ch = ch
        upstream = {owners[d][0] for k in ids for d in deps[k] if d in owners} - {ch}
        if any(c > ch for c in upstream):
            raise ValueError(f'Forward chapter reference at {ch}.{j}')
        direct = '、'.join(map(str, sorted(upstream))) or '–'
        code = '·'.join(x.split('_')[0] for x in path.split('/'))
        out.append(f'| [{ch}.{j}　{title}]({tex}#L{line}) | [{code}](../Pseudo-Proofs/{path}) '
                   f'| {len(ids)} | {direct} |')
        if j == lengths[ch]:
            out.append('')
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
