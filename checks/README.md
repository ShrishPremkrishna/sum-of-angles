# An independent check for dimensions 25 to 75

These two programs check the computations behind Theorem 1.5 for dimensions 25 to 75 a second time, without Lean. **The proof does not need them:** the [Lean proof](../lean/README.md) is complete and uses neither their code nor their results.

| File | What it checks |
|---|---|
| [check.cpp](check.cpp) | Proposition 4.2, the inequality for three lines for d = 75, with interval arithmetic in floating point numbers, on 69675 boxes of its own |
| [matrices.py](matrices.py) | the conditions of Lemma 4.5 for each d = 25, ..., 75, with rational numbers |
| [rows.txt](rows.txt) | the numbers of Table 1 |

To run both, which takes about ten seconds:

    make

It needs `clang++` or another C++17 compiler and Python 3, and no libraries. The first program must end with `All charts certified.`, the second with `All matrices are positive definite.` The compiler must not use fast math or fused operations. The `Makefile` sets the flags for this. `make test` runs the first program for d = 24, the other row of the table.

## How check.cpp bounds its errors

The charts and the zeros are those of Appendix A of the paper. On a box every function is a polynomial of degree at most 4 in three coordinates, with a number `e` that is at least the sum of the absolute errors of all coefficients.

- **Series.** Let m be the constant term of the argument and p the norm of the rest. For the root and the inverse root with q = p/m < 1 the terms of degree above 4 are at most q^5/(1 − q) times the value at m. For sin v and (sin v)/v they are at most p^5/(5! (1 − p/6)), and for arctan at most p^5/(5 (1 − p)). If a condition such as q < 1 fails, the box is halved.
- **Rounding.** One operation has a relative error of at most 1.12e-16. To `e` the program adds 2e-15 times the norm of the result for sums and products with a number, and 1e-14 times the product of the norms for products of two polynomials. All computed bounds are multiplied by 1 + 1e-12, and 1e-270 is added for underflow. In the last comparison it adds 1e-12 times the norm.
- **Boxes.** A box is halved only if its sides are at least 2^-40, so all corners and centers are exact.
- **Failures.** Invalid operations, overflow and divisions by zero are detected, and then the program fails. It also fails if a coefficient that is dropped as an exact zero is not zero within its error bound.

The code is under the [MIT license](../lean/LICENSE).
