# Lean proof

Lean 4.37.0-rc2 with Mathlib. Statements without proofs: [Statements.lean](AngleSum/Statements.lean), [PowerStatements.lean](AngleSum/PowerStatements.lean), [LowStatements.lean](AngleSum/LowStatements.lean), for dimensions up to 75 [Sharp/Statements.lean](AngleSum/Sharp/Statements.lean), with the largest dimension as a parameter, for at most 2d lines [ManyLines/Statements.lean](AngleSum/ManyLines/Statements.lean), and, for the three-line inequality `I`, [ThreeLine.lean](AngleSum/ThreeLine.lean). The final theorems are in [Main.lean](AngleSum/Main.lean), [Sharp/Main.lean](AngleSum/Sharp/Main.lean) (dimensions up to 38), [Bent/Main.lean](AngleSum/Bent/Main.lean) (dimensions up to 75) and [ManyLines/Main.lean](AngleSum/ManyLines/Main.lean). [Attained.lean](AngleSum/Attained.lean) shows where the bounds are attained, so that they are the largest values, and has the short remarks of the paper. Its statements come first, then their proofs.

| Folder | Content |
|---|---|
| `AngleSum/Checker` | the integer checker (`CertificateTrial.lean`), and the proof that boxes it accepts give the inequality for real numbers (`ChartSoundness.lean`) |
| `AngleSum/Cover` | the 6290 boxes in 13 files, written by [generate_certificate.py](generate_certificate.py) from the shapes of 13 binary trees |
| `AngleSum/Bounds` | positivity, the induction on the dimension, and the passage from finite sets to measures |
| `AngleSum/Powers` | powers of the angle and their cases of equality |
| `AngleSum/AllMeasures` | all measures in dimensions up to 24: the induction, and the same checker for two more inequalities |
| `AngleSum/AllMeasures/Cover` | their 11950 boxes in 26 files, written by [generate_low_dimensions.py](generate_low_dimensions.py) from the 26 trees in [low_dimension_trees.txt](low_dimension_trees.txt) |
| `AngleSum/Sharp` | the step from n to n+1 for any kernel that splits into positive parts (`Step.lean`), which `Bent` uses too, and an older and smaller proof for all measures in dimensions 25 to 38: one more three-line inequality, that of dimension 38, and fourteen mixtures of two rows (`Steps.lean`). The bound for dimensions up to 75 does not need this inequality |
| `AngleSum/Sharp/Cover` | its 13493 boxes in 76 files, and 13 files that join them, written by [generate_sharp.py](generate_sharp.py) from the 13 trees in [sharp_trees.txt](sharp_trees.txt). The trees come from [grow_sharp_trees.lean](grow_sharp_trees.lean), which is not trusted |
| `AngleSum/Bent` | all measures in dimensions 25 to 75: the same step as in `Sharp`, with two more functions in the kernel, which bend sharply near 0 and 1 (`Kernel.lean`). `Base.lean` has the two positive kernels, `Weights.lean` and `Split.lean` the positive parts, `Steps.lean` the rational conditions of the 51 steps, and `Trial.lean`, `Model.lean` and `Zeros.lean` the checker for the inequality of dimension 75 and its soundness |
| `AngleSum/Bent/Cover` | its 62533 boxes in 98 files, and 13 files that join them, written by [generate_bent.py](generate_bent.py) from the 13 trees in [bent_trees.txt](bent_trees.txt). The trees come from [grow_bent_trees.lean](grow_bent_trees.lean), which is not trusted |
| `AngleSum/ManyLines` | N lines in dimension d have a sum of K of at least N − d, and the repeated basis is best for N ≤ 2d: the three-line inequality by calculus, and an induction on N. It uses no boxes |

Every box is evaluated by the kernel (`decide +kernel`). There is no `native_decide` and no `sorry`, and only the axioms `propext`, `Classical.choice` and `Quot.sound` occur.

To check everything, run two scripts:

    lake exe cache get
    LEAN_PACKAGE_DIR=$PWD/.lake/packages JOBS=4 ./check.sh
    LEAN_PACKAGE_DIR=$PWD/.lake/packages AngleSum/ManyLines/check.sh

The first compiles all files with warnings as errors, compares the statements and axioms of all theorems except those for at most 2d lines and those in `Attained.lean`, which checks its own axioms, with [audit.txt](audit.txt), compares the 239 files of boxes with the output of the generators, and sends every file through the kernel a second time. It takes about a day of processor time; if it is interrupted, `RESUME=1` keeps what is done. `lake build` does only the first part.

The second compares the statements and axioms of the part for at most 2d lines with their own [audit.txt](AngleSum/ManyLines/audit.txt). It compiles that part again and sends it through the kernel. It takes about a minute and can also be run alone.
