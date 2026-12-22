"""Validate the evaluation targets or emit exact TeX as JSON Lines."""
import argparse
import csv
import hashlib
import json
import re
import tarfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def read(name):
    with (ROOT / name).open(encoding='utf8', newline='') as stream:
        return list(csv.DictReader(stream))


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def extract(paper, row, source, archives):
    slot = row['slot']
    name = row['tex_file']
    if paper['source_folder']:
        path = (source / paper['source_folder'] / name).resolve()
        require(path.is_relative_to(source.resolve()), f'Invalid path {path}')
        content = path.read_text(encoding='utf8', errors='replace')
    else:
        path = archives / (slot + '.src')
        require(digest(path.read_bytes()) == row['archive_sha256'],
                f'Archive mismatch for {path}, expected arXiv {row["arxiv_id"]}')
        with tarfile.open(path) as archive:
            matches = [m for m in archive if m.isfile() and m.name.removeprefix('./') == name]
            require(len(matches) == 1 and matches[0].size < 5000000, f'Invalid member {name}')
            content = archive.extractfile(matches[0]).read().decode('utf8', 'replace')
    lines = content.split('\n')
    raw = '\n'.join(lines[int(row['first_line']) - 1:int(row['last_line'])])
    require(digest(raw.encode()) == row['span_sha256'], f'Slot {slot} statement changed in {name}')
    return raw


def index(papers, targets):
    lines = [
        '# What Tex2Lean should prove for each paper',
        '',
        'The required column defines the evaluation. Each link opens the pinned arXiv PDF at the '
        'first page of the statement. Prove **all linked statements** in a row for one paper point. '
        'The summaries give orientation only. Other results mentioned in the summaries are optional.',
        '',
        '[Scoring, caveats and exact TeX extraction](evaluation.md) · '
        '[Statement manifest](main-results.csv) · [Algorithm boxes](index.md)',
        '',
        '| Slot | Paper and source | Required statements | Scope |',
        '|---:|---|---|---|',
    ]
    for slot, paper in papers.items():
        group = [t for t in targets if t['slot'] == slot]
        first = group[0]
        arxiv = first['arxiv_id']
        require(all((r['arxiv_id'], r['summary'], r['archive_sha256']) ==
                    (arxiv, first['summary'], first['archive_sha256']) for r in group),
                f'Inconsistent group {slot}')
        links = ', '.join(
            f"[{r['statement']} (p. {r['pdf_page']})](https://arxiv.org/pdf/{arxiv}#page={r['pdf_page']})"
            for r in group)
        title = paper['title'].replace('|', '∣')
        lines.append(f"| {slot} | [{title}](https://arxiv.org/abs/{arxiv}) | {links} | {first['summary']} |")
    return '\n'.join(lines) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources', type=Path, help='potential_papers_tex2lean checkout')
    parser.add_argument('--archives', type=Path, help='directory of arXiv files named SLOT.src')
    parser.add_argument('--slot', type=int, choices=range(1, 101), metavar='1..100')
    parser.add_argument("--print-index", action="store_true", help="render Markdown")
    parser.add_argument('--emit', action='store_true', help='print verified statements as JSONL')
    args = parser.parse_args()
    papers = {p['slot']: p for p in read('papers.csv')}
    targets = read('main-results.csv')
    counts = Counter(r['slot'] for r in targets)
    require(set(counts) == set(papers) == set(map(str, range(1, 101))), 'Missing or extra slots')
    require(len(targets) == len({(r['slot'], r['statement']) for r in targets}) == 138,
            'Expected 138 distinct statement IDs')
    checked = 0
    for row in targets:
        slot = row['slot']
        paper = papers[slot]
        require(row['title'] == paper['title'] and
                re.fullmatch(re.escape(paper['arxiv_id'].split('v')[0]) + r'v[1-9]\d*', row['arxiv_id']) and
                ('v' not in paper['arxiv_id'] or row['arxiv_id'] == paper['arxiv_id']) and
                bool(row['archive_sha256']) == (not paper['source_folder']) and
                int(row['pdf_page']) > 0 and 0 < int(row['first_line']) <= int(row['last_line'])
                and re.fullmatch('[0-9a-f]{64}', row['span_sha256']), f'Bad target in slot {slot}')
        if args.slot and int(slot) != args.slot:
            continue
        if args.emit or args.sources or args.archives:
            require(args.sources if paper['source_folder'] else args.archives,
                    f"Slot {slot} requires " + ('--sources' if paper['source_folder'] else '--archives'))
            raw = extract(paper, row, args.sources, args.archives)
            checked += 1
            if args.emit:
                print(json.dumps(dict(row, tex=raw, source_folder=paper['source_folder']),
                                 ensure_ascii=False))
    rendered = index(papers, targets)
    if args.print_index:
        print(rendered, end="")
        return
    require(rendered == (ROOT / "main-results.md").read_text(encoding="utf8"), "Stale main-results.md")
    if not args.emit:
        print(f'Validated {len(counts)} slots and {len(targets)} targets. Verified {checked} TeX spans.')


if __name__ == '__main__':
    main()
