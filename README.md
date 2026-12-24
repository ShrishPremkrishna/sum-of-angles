# Sums of angles between lines in higher dimensions

Shrish Premkrishna · December 2026

[Paper (PDF)](paper/angles.pdf) · [LaTeX source](paper/angles.tex) · [Lean proof](lean/README.md)

How should one place N lines through the origin so that the sum of the angles between them is as large as possible? Fejes Tóth conjectured in 1959 for three dimensions, and others later for every dimension, that the best choice is the axes of an orthonormal basis, each repeated as evenly as possible.
In terms of probability measures: the mean angle between two independent random lines in d dimensions should be at most (π/2)(1 − 1/d). **This is still open in general.** Here are five results.

- **Dimensions up to 24.** The bound holds for every measure if d ≤ 24. This is the conjecture in these dimensions for all N divisible by d, and new for 4 ≤ d ≤ 24 as far as we know. For other N > d this does not settle the conjecture.
- **Tight frames, every d.** The bound holds for every isotropic measure. In particular, the angles between the vectors of a unit-norm tight frame of N vectors sum to at most (π/2)(N² − N²/d) over ordered pairs. This is sharp when d divides N.
- **Powers of the angle, every d.** For every p ≥ 7/6 and every measure, the mean p-th power of the angle is at most (π/2)^p (1 − 1/d). Equality holds only for an orthonormal basis with equal weights.
- **All measures, every d.** The mean angle is at most (π/2)(1 − 0.9476/d).
- **At most 2d lines, every d.** For N ≤ 2d the repeated basis is best, for every d. This follows from an inequality of Chen, Hu and Xu, stated for dimension three and averaged over all directions: in the case k = 1 its proof does not use the dimension. We give a second proof, also without a computer. For N > 2d and d ≥ 4 the conjecture stays open, apart from the multiples of d with d ≤ 24 above.

The second, third and fourth follow from one inequality. Let K = 1 − angle/(π/2). For independent X, Y with the same distribution, the mean of (3/5) K(X,Y) + (2/5) ⟨X,Y⟩² is at least 1/d.

**The proof** is an induction on the dimension by projecting along a line of the configuration. It needs one inequality for three lines, which does not depend on d. A computer checks it with exact integers on 6290 boxes. For dimensions up to 24 there are two more inequalities of this kind, with 11950 boxes. For at most 2d lines the induction is on the number of lines, and its inequality for three lines is proved without a computer.

**What was known.** The conjecture is proved for d = 2 (Fodor, Vígh and Zarnócz 2016; Bilyk and Matzke, [arXiv:1801.07837](https://arxiv.org/abs/1801.07837)) and for d = 3 (Chen, Hu and Xu, [December 2026](https://github.com/ZhefengXu/On-the-Fejes-Toth-problem-in-dimension-three), with Lean; for at most seven lines also Ben-Av, Chen, Goldberger and Okoudjou, [arXiv:2612.31643](https://arxiv.org/abs/2612.31643), and for at most nine lines Eriksson, [AIRR deposit of December 22, 2026](https://airr.science/papers/ARR-2026-6KWSA3PP4Q8SGSWY/versions/v1/), which we have not checked).
Glazyrin and Park ([arXiv:1901.06096](https://arxiv.org/abs/1901.06096)) proved that the cosines of the angles between N lines sum to at least N − d. Our bound for at most 2d lines is the same with 1 − angle/(π/2) in place of the cosine, and implies that one.
For d+1 and d+2 lines in every dimension d, proofs were written at a hackathon on September 26, 2026 by [Biscotti, Lazar, Pazienza and Volpini](https://github.com/lorenzopazienza/bainsa-hackathon-2026) and by [Pelteshki and teammates](https://github.com/mpelteshki/climbing-to-the-frontier); we have not checked them. The second repository also proposes the bound for at most 2d lines as a next step, and the first reduces that case to an open statement about graphs; we have not found an earlier proof.
On December 22 and 23, 2026 (UTC), [Blake Stone](https://github.com/blakestone-x/math/tree/main/Discrete-Geometry) posted proofs, which we have not checked either, for d+1 and d+2 lines with the cases of equality, for seven lines in four dimensions, and for all N, d and weights if every line has at most two nonzero coordinates in one common orthonormal basis, as well as a reduction of d+k lines for each fixed k to finitely many dimensions, and explicit exponents below 2 for powers of the angle.
Bilyk and Matzke have the constant 69/(25π) = 0.8785 in place of 0.9476 for every d. Eriksson's paper of December 21, 2026 (named below for powers), which we have not checked, has 0.9 for every d.
The question for powers is due to Lim and McCann ([arXiv:2007.13052](https://arxiv.org/abs/2007.13052)), who, with an appendix by Bilyk, Glazyrin, Matzke, Park and Vlasiuk, settled p ≥ 2 and slightly less. Duncan ([December 2026](https://doi.org/10.5281/zenodo.24961768)) has p ≥ 1.590 for every d ≥ 3, also for complex and quaternionic lines and the Cayley plane, and smaller p in low dimensions. Eriksson ([December 21, 2026](https://airr.science/papers/ARR-2026-6E1E6B75NP88BT5V/versions/v1/), which we have not checked) has p ≥ 4/3 for every measure and every d, and also results for N lines that go beyond our N ≤ 2d: evenly repeated bases are exactly optimal for p ≥ 5/3, and for p ≥ 4/3 if d divides N or N ≥ 100d.

**What is formal.** Lean proves all of this, including the computation, which its kernel repeats. The statements are in [Statements.lean](lean/AngleSum/Statements.lean), [PowerStatements.lean](lean/AngleSum/PowerStatements.lean), [LowStatements.lean](lean/AngleSum/LowStatements.lean) and, for at most 2d lines, [ManyLines/Statements.lean](lean/AngleSum/ManyLines/Statements.lean), without proofs. For at most 2d lines the formal proof is our second one. The table is in Section 7 of the paper.

**Provenance.** AI systems (OpenAI Codex and Anthropic Claude) found the proofs, wrote the Lean formalization, searched the literature and wrote the paper. No person has checked the arguments. The literature search was not exhaustive.

Version 2 adds the result for at most 2d lines (Theorem 1.6 and Section 6).

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). The code in `lean` is under the [MIT license](lean/LICENSE).
