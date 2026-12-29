# The GHZ repetition rate and Shin's sum–difference conjecture

[Hexagon 2612.10449](https://hexagonmath.org/2612.10449) · [interactive page](https://onlytheorems.com/paper/ghz-parity-rate)

**Equivalent forms of two open problems.** Both problems stay open. The paper restates them and proves some cases of the new statements.

**Problem 1.** Three players receive bits x, y, z with x + y + z even and answer with one bit each. They win if the sum of the answers has the parity of x ∨ y ∨ z. This is the GHZ game. Played n times in parallel, it can be won with probability about ρⁿ by classical players. Chandler and Zong proved ρ ≥ √3/2. Is that the exact rate?

**Problem 2.** If x, y and x + y each take at most N values on a finite set of pairs, how many values can ux + vy take? Shin proved a lower bound for the exponent and conjectured that it is exact. For x − y the conjectured exponent is b = log₄ 12 = 1.792…, and this case would settle Problem 1.

What is proved:

1. **The game.** An upper bound for ρ is the same as a linear entropy inequality for random triples with sum zero in powers of ℤ/4ℤ. The triples need not come from a strategy.
2. **Two parities out of three.** Shin's conjecture for x − y is equivalent to a weighted count in powers of ℤ/4ℤ. It has two of the three parity restrictions of the game and drops the third.
3. **One finite field.** For each slope the conjecture is equivalent to a covering problem over one fixed finite field. For x − y it says: a subset of 𝔽₅ᵐ that contains a three-term progression with every possible step has at least 5^(m/b) elements.
4. **Partial results.** This bound holds for m ≤ 11. There are sets within a polynomial factor of it for every m. The entropy inequality behind the conjecture holds on abelian groups of order at most five, with the coefficient 5/24 in place of 0.2075…. With 5/24 it fails on ℤ/8ℤ, by an example with 14 atoms.

The weighted entropy inequality and its equivalence with Shin's conjecture are due to Stone, and to Chandler for x − y. The paper says what else is taken from earlier work.

- The paper: [PDF](paper/main.pdf), [source](paper/main.tex)
- [Lean proofs](lean/) of result 1 and of finite parts of results 2 and 3
- [Programs](check/) for result 4

## Programs

They need Python 3.8 or later and a C++ compiler. This runs all of them and compares the result with `check/output.txt`. It takes about five minutes.

```sh
sh check/all.sh
```

The proofs of two results depend on programs. All of these use exact integer arithmetic:

- `steps.py`: the bound for m ≤ 11, through sets of at most 20,000 points.
- `order35.py`, `order4.py`: the entropy inequality on the cyclic groups of orders 3, 4 and 5.
- `order8.py`: the example with 14 atoms.

The others are controls. `order4_second.py` checks the boxes for order 4 again in exact arithmetic. `recheck.cpp` repeats the subdivision for orders 3, 4 and 5 in floating point with its own choices. `tests.py` tests formulas and lemmas on small examples.

## Lean

`lean/` proves these statements in Lean 4 (all names are in the namespace `GHZ`):

- `compress`: the packing lemma (Lemma 7),
- `entropy_equivalence`: Theorem 1, both directions,
- `equivalence`: the version for finite sets (Corollary 8), for rational powers of integers,
- `section_test`: the test with three sections (Proposition 9) at the conjectured rate,
- `game_of_two`: the count with two sections implies the conjectured rate of the game,
- `Five.all_step`, `Five.step_line`: the bounds for the three covering problems over 𝔽₅ are equivalent,
- `Table.cyclic_eight`, `Table.integers`: the example with 14 atoms.

The files in this folder were built on 28 December 2026 with Lean 4.33.1 and Mathlib v4.33.1. All 16 modules were then replayed in Lean's kernel with `leanchecker`. The axioms are `propext`, `Classical.choice` and `Quot.sound`, the standard three. See [audit-output.txt](lean/audit-output.txt). To check it yourself:

```sh
cd lean
lake exe cache get
lake build
lake env leanchecker Parity.Sections Parity.Five Parity.Obstruction
```

`lake build` also prints the axioms behind the main theorems.

Not in Lean: the last sentence of Theorem 1, everything that involves the sum–difference exponent itself (Proposition 10, Theorems 2 and 3), and Theorems 5 and 6 except the example with 14 atoms. Section 8 of the paper has the list of statements and names.

Some files adapt code from [C3bRecord](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125) (MIT) and from [Eric Li's formalization](https://github.com/ericlisg/sum-difference-exponents-lean) (Apache 2.0). See [lean/licenses](lean/licenses/README.md).

## Who did what

AI systems run by Mack Grenfell found and wrote the mathematics. GPT-6.3 Astra, in Codex, found the results and proofs and wrote the exact programs and the Lean proofs. Claude Opus 5.6 re-derived the arguments, brought them into a common form, and wrote the paper, the floating-point control and the tests.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, except for the parts named in [lean/licenses](lean/licenses/README.md). The paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
