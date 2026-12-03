import Mathlib

/-!
# Cartan–Brauer–Hua theorem, statement B (Gauss, blind formalizer)

Source (issue TuriMath/cartan-brauer-hua-theorem#1, quoting Wikipedia "Cartan–Brauer–Hua theorem"):
> let D be a division ring and let K ⊆ D be a division subring containing the same multiplicative
> identity. Suppose that x K x⁻¹ ⊆ K for every x ∈ D^×, where D^× = D ∖ {0} […]. Then either
> K ⊆ Z(D) or K = D, where Z(D) denotes the center of D.

Elementary phrasing: `K` is a plain `Set D` with every closure property written out by hand, the
center is written as "commutes with every element of D", and `K = D` is written as "every element
of D lies in K". No `Subfield`/`Subring`/`Set.center` bundling is used.

Line-by-line mapping:
* "D be a division ring"                    ↦ `(D : Type u) [DivisionRing D]` (Mathlib's `DivisionRing`
                                               is associative, unital, nontrivial, nonzero elements invertible)
* "K ⊆ D"                                   ↦ `(K : Set D)`
* "division subring … same identity"        ↦ `0 ∈ K`, `1 ∈ K`, closed under `+`, unary `-`, `*`,
                                               and `a⁻¹` for nonzero `a ∈ K` (subtraction follows from `+` and `-`)
* "x K x⁻¹ ⊆ K for every x ∈ D^×"           ↦ `∀ x : D, x ≠ 0 → ∀ k ∈ K, x * k * x⁻¹ ∈ K`
* "either K ⊆ Z(D)"                         ↦ `∀ k ∈ K, ∀ d : D, k * d = d * k`
* "or K = D"                                ↦ `∀ d : D, d ∈ K`
* "either … or …" (not exclusive)           ↦ `∨`
-/

universe u

open Quaternion

namespace TuriMath.CartanBrauerHua.B

/-- The Cartan–Brauer–Hua theorem, stated elementarily. -/
def Statement : Prop :=
  ∀ (D : Type u) [DivisionRing D] (K : Set D),
    (0 : D) ∈ K →
    (1 : D) ∈ K →
    (∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) →
    (∀ a ∈ K, -a ∈ K) →
    (∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) →
    (∀ a ∈ K, a ≠ 0 → a⁻¹ ∈ K) →
    (∀ x : D, x ≠ 0 → ∀ k ∈ K, x * k * x⁻¹ ∈ K) →
    (∀ k ∈ K, ∀ d : D, k * d = d * k) ∨ (∀ d : D, d ∈ K)

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- In any division ring, `K = D` (all of `D`) satisfies every hypothesis. -/
example (D : Type u) [DivisionRing D] :
    let K : Set D := Set.univ
    (0 : D) ∈ K ∧ (1 : D) ∈ K ∧ (∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) ∧ (∀ a ∈ K, -a ∈ K) ∧
    (∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) ∧ (∀ a ∈ K, a ≠ 0 → a⁻¹ ∈ K) ∧
    (∀ x : D, x ≠ 0 → ∀ k ∈ K, x * k * x⁻¹ ∈ K) := by
  simp

/-- In any division ring, the center `{k | ∀ d, k * d = d * k}` satisfies every hypothesis,
so the first branch of the conclusion is not vacuous either. -/
example (D : Type u) [DivisionRing D] :
    let K : Set D := {k | ∀ d : D, k * d = d * k}
    (0 : D) ∈ K ∧ (1 : D) ∈ K ∧ (∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) ∧ (∀ a ∈ K, -a ∈ K) ∧
    (∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) ∧ (∀ a ∈ K, a ≠ 0 → a⁻¹ ∈ K) ∧
    (∀ x : D, x ≠ 0 → ∀ k ∈ K, x * k * x⁻¹ ∈ K) := by
  intro K
  refine ⟨fun d => by simp, fun d => by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb d
    simp only [K, Set.mem_ofPred_eq] at ha hb
    rw [add_mul, mul_add, ha, hb]
  · intro a ha d
    simp only [K, Set.mem_ofPred_eq] at ha
    rw [neg_mul, mul_neg, ha]
  · intro a ha b hb d
    simp only [K, Set.mem_ofPred_eq] at ha hb
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  · intro a ha _ d
    simp only [K, Set.mem_ofPred_eq] at ha
    have hc : a ∈ Set.center D := Semigroup.mem_center_iff.mpr (fun g => (ha g).symm)
    exact (Semigroup.mem_center_iff.mp (Set.inv_mem_center hc) d).symm
  · intro x hx k hk d
    simp only [K, Set.mem_ofPred_eq] at hk ⊢
    have hxk : x * k * x⁻¹ = k := by
      rw [← hk x, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    rw [hxk, hk d]

/-! ## Concrete cases -/

/-- For `D = ℚ`, `K = ℚ`: the second branch holds, `5 ∈ K`. -/
example : (5 : ℚ) ∈ (Set.univ : Set ℚ) := Set.mem_univ _

/-- In Hamilton's quaternions over `ℚ`, conjugating `i` by `j` gives `-i`:
`j * i * j⁻¹ = -i`. So the hypothesis `x K x⁻¹ ⊆ K` really moves elements around. -/
example :
    let i : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
    let j : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
    j * i * j⁻¹ = -i := by
  intro i j
  have hj : j⁻¹ = -j := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp [j]
  rw [hj]
  ext <;> simp [i, j]

/-- In `ℍ[ℚ]`, `i * j ≠ j * i`, so the first branch "K ⊆ Z(D)" fails for `K = D`:
the two branches are genuinely different. -/
example :
    let i : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
    let j : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
    i * j ≠ j * i := by
  intro i j h
  have := congrArg QuaternionAlgebra.imK h
  simp [i, j] at this
  norm_num at this

end TuriMath.CartanBrauerHua.B
