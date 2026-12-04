# Cartan–Brauer–Hua theorem

Let `D` be a division ring and `K` a division subring of `D` (a `Subfield D` in Mathlib's sense, not required to be commutative) containing the identity of `D`. If `x k x⁻¹ ∈ K` for every nonzero `x ∈ D` and every `k ∈ K`, then either `K ⊆ Z(D)` or `K = D`. The statement is universe-polymorphic in `D`.

**Source:** Wikipedia, "Cartan–Brauer–Hua theorem"; T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Theorem 13.17.
**Status:** verified, Tier 3.

## What is checked

`Theorems/CartanBrauerHua/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The proof is elementary and does not use Hua's identity. The key lemma (`comm_of_not_mem`): an element `a ∈ K` commutes with every `b ∉ K`, by comparing the conjugates of `a` by `b` and by `1 + b` (both lie in `K`; if they differ, `b` would lie in `K`, a contradiction). Then, if `K ≠ D`, take `x ∉ K` and `a ∈ K`; for any `g ∈ K` both `x` and `x + g` lie outside `K`, so both commute with `a`, and cancelling gives that `g` commutes with `a`; for `g ∉ K` the key lemma applies directly. So `K ⊆ Z(D)`. The only fiddly step was cancellation in a noncommutative ring.

Main Mathlib lemmas: `Subfield.sub_mem`, `Subfield.inv_mem`, `Subfield.mul_mem`, `Semigroup.mem_center_iff`, `inv_mul_cancel₀`, `sub_eq_sub_iff_add_eq_add`, `add_left_cancel`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
