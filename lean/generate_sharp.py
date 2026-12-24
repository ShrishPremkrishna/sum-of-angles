"""Write the files AngleSum/Sharp/Cover/*.lean from the subdivision trees in sharp_trees.txt.

    python3 generate_sharp.py [folder]

One line per chart and sign: chart, sign, and the tree in preorder, 0 for a closed box and j+1 for a box
halved along coordinate j. All bounds are recomputed by Lean. `Root*` joins the parts of one tree.
"""
from pathlib import Path
import sys

F, PART = 1 << 64, 250          # leaves per file, at most


def start(i):
    y = (0, 3*F//4) if i in (0, 2) else (3*F//4, F) if i == 1 else (0, F)
    return ((0, F), y, (F//4, F) if i == 1 else (0, F))


class Node:
    def __init__(self, seq, depth, box):
        self.depth, self.box, j = depth, box, int(next(seq))-1
        self.j, self.kids = j, []
        if j >= 0:
            (a, b), rest = box[j], list(box)
            for half in ((a, (a+b)//2), ((a+b)//2, b)):
                rest[j] = half
                self.kids.append(Node(seq, depth+1, tuple(rest)))
        self.leaves = sum(k.leaves for k in self.kids) or 1


def main(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for old in folder.glob('*.lean'):
        old.unlink()
    for line in (Path(__file__).resolve().parent/'sharp_trees.txt').read_text().split('\n'):
        if not line:
            continue
        i, sign, tree = line.split()
        seq = iter(tree)
        root, tag, count = Node(seq, 0, start(int(i))), i+sign, 0
        assert next(seq, None) is None
        flag, names, parts, room, top = ('false', 'true')[int(sign)], {}, [], 0, []

        def emit(node, out):
            nonlocal count
            for kid in node.kids:
                if id(kid) not in names:
                    emit(kid, out)
            names[id(node)] = name = f'b{tag}_{count}'
            count += 1
            box = ', '.join(f'⟨{a},{b}⟩' for a, b in node.box)
            proof = f'.split {node.j} ' + ' '.join(names[id(k)] for k in node.kids) if node.kids \
                else '.leaf (by decide +kernel)'
            out.append(f'theorem {name} : Cover {i} {flag} {node.depth} ⟨{box}⟩ := {proof}')

        def split(node):                # subtrees of at most PART leaves, packed in order
            nonlocal room
            if node.leaves > PART:
                for kid in node.kids:
                    split(kid)
                return
            if not parts or room + node.leaves > PART:
                parts.append([])
                room = 0
            room += node.leaves
            emit(node, parts[-1])

        split(root)
        if id(root) not in names:
            emit(root, top)
        head = ['set_option maxRecDepth 8192', 'set_option maxHeartbeats 4000000',
                'set_option Elab.async false', 'namespace Trial.Sharp']
        for k, part in enumerate(parts):
            (folder/f'Part{tag}_{k:02}.lean').write_text('\n'.join(
                ['import AngleSum.Sharp.Trial', *head, *part, 'end Trial.Sharp', '']))
        (folder/f'Root{tag}.lean').write_text('\n'.join(
            [*(f'import AngleSum.Sharp.Cover.Part{tag}_{k:02}' for k in range(len(parts))), *head, *top,
             f'theorem root{tag} : Cover {i} {flag} 0 (start {i}) := {names[id(root)]}',
             'end Trial.Sharp', '']))
        print(tag, root.leaves, len(parts), file=sys.stderr)


if __name__ == '__main__':
    main(Path(sys.argv[1] if len(sys.argv) > 1 else 'AngleSum/Sharp/Cover'))
