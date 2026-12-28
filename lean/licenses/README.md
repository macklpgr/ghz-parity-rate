# Third-party code

- `Parity/Entropy.lean` is the entropy module of [C3bRecord](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125) (commit f1fde600), with one lemma from another file of that project added at the end. MIT licence. The file carries the notice.
- `Parity/Law.lean` and `Parity/Typical.lean` adapt the typical-set argument in [Sum–Difference Exponents and Rational Complexity in Lean](https://github.com/ericlisg/sum-difference-exponents-lean) by Eric Li. They were changed to work with arbitrary observations. Apache License 2.0, see `Apache-2.0.txt` and the citation file `Eric-Li.cff`.

Everything else in `lean/` is under the MIT licence of this repository. Mathlib and its dependencies are downloaded by `lake` and are not part of it.
