"""Validate the current release and check or print its Markdown index."""
import argparse
import csv
from collections import Counter
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent
HEADER = """# 100 algorithms and results

Open a box link to inspect the algorithm in the PDF. The [manifest](papers.csv) gives the exact statement location. See the [screening criteria](README.md), [box screening](changes.md) and [venue balance](venues.md).

| Slot | Paper | Venue | Algorithm box | Result | Target |
|---:|---|---|---|---|---|
"""


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def validate(papers):
    require([p['slot'] for p in papers] == list(map(str, range(1, 101))),
            'Expected one row per slot in order from 1 through 100')
    for field in ('title', 'arxiv_id', 'box_url'):
        keys = [p[field].strip().casefold() for p in papers]
        if field == 'arxiv_id':
            keys = [key.split('v')[0] for key in keys]
        require(len(set(keys)) == 100, f'Duplicate {field}')
    for p in papers:
        slot = p['slot']
        for field in ('title', 'arxiv_id', 'algorithm', 'algorithm_location', 'box_label',
                      'result', 'result_location', 'scope', 'venue', 'venue_url'):
            require(p[field].strip(), f'Slot {slot} lacks {field}')
        require(p['format'] == 'pseudocode' and p['box_style'] in {'framed', 'ruled', 'shaded'},
                f'Slot {slot} needs an algorithm box')
        page = int(p['pdf_page'])
        require(page > 0 and p['box_url'].endswith(f'#page={page}'),
                f'Slot {slot} has an inconsistent PDF page')
        if p['historical_folder']:
            require((DIRECTORY.parent / p['historical_folder'] / 'paper.pdf').is_file(),
                    f'Slot {slot} has a missing historical PDF')
    venues, years = zip(*(p['venue'].rsplit(' ', 1) for p in papers))
    require(Counter(years) == {'2025': 50, '2026': 50}, 'Expected 50 papers per year')
    require(max(Counter(venues).values()) <= 13, 'Venue exceeds the 13-paper cap')


def index(papers):
    lines = [HEADER]
    for p in papers:
        title = p['title'].replace('|', '∣')
        lines.append(f"| {p['slot']} | [{title}]({p['venue_url']}) | {p['venue']} | "
                     f"[{p['box_label']}, p. {p['pdf_page']}]({p['box_url']}) | "
                     f"{p['result']} | {p['scope']} |\n")
    return ''.join(lines)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--print-index', action='store_true', help='print the validated index to stdout')
    args = parser.parse_args()
    with (DIRECTORY / 'papers.csv').open(encoding='utf-8', newline='') as source:
        papers = list(csv.DictReader(source))
    validate(papers)
    expected = index(papers)
    if args.print_index:
        print(expected, end='')
    else:
        require(expected == (DIRECTORY / 'index.md').read_text(encoding='utf-8'),
                'Index differs from manifest. Regenerate it with --print-index.')
        print('Validated 100 papers and the Markdown index.')
