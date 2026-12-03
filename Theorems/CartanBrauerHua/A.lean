import Mathlib

/-!
# Cartan–Brauer–Hua theorem — statement A (Noether)

Source: Wikipedia, "Cartan–Brauer–Hua theorem" (1000+ list item "Brauer–Cartan–Hua theorem");
Lam, *A First Course in Noncommutative Rings*, Thm 13.17.
-/

namespace TuriMath.CartanBrauerHua.A

universe u

/-- **Cartan–Brauer–Hua.** Mapping from the source quote to Lean:

* "let `D` be a division ring" — `D : Type u` with `[DivisionRing D]`. Mathlib's `DivisionRing`
  is associative, unital, `Nontrivial` (so `D` is a nonzero ring) and every `x ≠ 0` has `x⁻¹`,
  matching the source's definition. Universe-polymorphic: the source puts no size bound on `D`.
* "let `K ⊆ D` be a division subring containing the same multiplicative identity" —
  `K : Subfield D`. For a `DivisionRing`, Mathlib's `Subfield` is exactly a subset containing
  `0` and `1` (the identity of `D`) and closed under `+`, `-`, `*` and `⁻¹`; it does not require
  commutativity.
* "`x K x⁻¹ ⊆ K` for every `x ∈ D^×`, `D^× = D \ {0}`" —
  `∀ x : D, x ≠ 0 → ∀ k ∈ K, x * k * x⁻¹ ∈ K`.
* "Then either `K ⊆ Z(D)`" — `(K : Set D) ⊆ Set.center D`, Mathlib's center of `D`.
* "or `K = D`" — `K = ⊤`, the subfield whose carrier is all of `D`.
* "either … or …" — plain `∨`; the source does not claim the cases are exclusive. -/
def Statement : Prop :=
  ∀ (D : Type u) [DivisionRing D] (K : Subfield D),
    (∀ x : D, x ≠ 0 → ∀ k ∈ K, x * k * x⁻¹ ∈ K) →
      (K : Set D) ⊆ Set.center D ∨ K = ⊤

/-! ## Sanity section: the hypotheses can all hold at once. -/

/-- In any division ring, `K = ⊤` (all of `D`) satisfies the conjugation hypothesis. -/
example (D : Type u) [DivisionRing D] :
    ∀ x : D, x ≠ 0 → ∀ k ∈ (⊤ : Subfield D), x * k * x⁻¹ ∈ (⊤ : Subfield D) :=
  fun _ _ _ _ => Subfield.mem_top _

/-- A concrete instance: `D = ℚ`, `K = ⊥` (the prime subfield). -/
example : ∀ x : ℚ, x ≠ 0 → ∀ k ∈ (⊥ : Subfield ℚ), x * k * x⁻¹ ∈ (⊥ : Subfield ℚ) := by
  intro x hx k hk
  rw [mul_comm x k, mul_assoc, mul_inv_cancel₀ hx, mul_one]
  exact hk

end TuriMath.CartanBrauerHua.A
