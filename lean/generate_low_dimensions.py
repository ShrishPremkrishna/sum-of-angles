"""Write the 26 files AngleSum/AllMeasures/Cover/Check*.lean from the shapes of the subdivision trees.

    python3 generate_low_dimensions.py [folder]

Each line of low_dimension_trees.txt is one tree in preorder, in hexadecimal, most significant bit
first. 1 splits, 0 closes the box. All bounds are recomputed by Lean.
"""
from pathlib import Path
import sys

# End of the segment (0 or 1), chart, sign. Chart 3 is needed for one sign only.
CASES = [(e, i, j) for e in range(2) for i in range(7) for j in range(2) if (i, j) != (3, 1)]


def cover(e, i, j, bits):
    flag = lambda b: str(bool(b)).lower()
    name = lambda d, p: f'box_{e}{i}{j}_{d}_{p}'
    seq = iter(bits)

    def walk(d, p):
        sign = f'theorem {name(d, p)} : Cover {flag(e)} {i} {flag(j)} {d} {p} :='
        if next(seq) == '0':
            yield f'{sign} .leaf (by decide +kernel)'
        else:
            yield from walk(d+1, p)
            yield from walk(d+1, p+(1 << d))
            yield f'{sign} .split {name(d+1, p)} {name(d+1, p+(1 << d))}'
    lines = list(walk(0, 0))
    assert next(seq, None) is None
    return '\n'.join([
        'import AngleSum.AllMeasures.Trial', 'set_option maxRecDepth 8192',
        'set_option maxHeartbeats 4000000', 'set_option Elab.async false',
        'namespace Trial.AllMeasures', *lines, 'end Trial.AllMeasures', ''])


if __name__ == '__main__':
    folder = Path(sys.argv[1] if len(sys.argv) > 1 else 'AngleSum/AllMeasures/Cover')
    folder.mkdir(parents=True, exist_ok=True)
    trees = (Path(__file__).resolve().parent / 'low_dimension_trees.txt').read_text().split()
    assert len(trees) == len(CASES)
    for case, tree in zip(CASES, trees):
        name = 'Check' + ''.join(map(str, case))
        (folder / f'{name}.lean').write_text(cover(*case, bin(int(tree, 16))[2:]))
