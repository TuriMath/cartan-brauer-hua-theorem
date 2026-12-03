import Theorems.CartanBrauerHua.A

namespace TuriMath.CartanBrauerHua

universe u

/-- Key lemma: an element of `K` commutes with every element outside `K`. -/
theorem comm_of_not_mem {D : Type u} [DivisionRing D] (K : Subfield D)
    (h : ∀ x : D, x ≠ 0 → ∀ k ∈ K, x * k * x⁻¹ ∈ K) {a b : D} (ha : a ∈ K) (hb : b ∉ K) :
    b * a = a * b := by
  have hb0 : b ≠ 0 := fun h0 => hb (h0 ▸ K.zero_mem)
  have hb1 : 1 + b ∉ K := fun hm => hb (by simpa using K.sub_mem hm K.one_mem)
  have hb10 : 1 + b ≠ 0 := fun h0 => hb1 (h0 ▸ K.zero_mem)
  have hk := h b hb0 a ha
  have hk' := h (1 + b) hb10 a ha
  set k := b * a * b⁻¹ with hkdef
  set k' := (1 + b) * a * (1 + b)⁻¹ with hk'def
  have e1 : b * a = k * b := by rw [hkdef, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
  have e2 : (1 + b) * a = k' * (1 + b) := by
    rw [hk'def, mul_assoc, inv_mul_cancel₀ hb10, mul_one]
  have e3 : (k - k') * b = k' - a := by
    have : a + b * a = k' + k' * b := by
      have := e2; rw [add_mul, one_mul, mul_add, mul_one] at this; exact this
    rw [e1] at this
    rw [sub_mul, sub_eq_sub_iff_add_eq_add, add_comm (k * b) a]
    exact this
  by_cases hkk : k - k' = 0
  · rw [hkk, zero_mul] at e3
    have : k' = a := (sub_eq_zero.mp e3.symm)
    have hk_eq : k = k' := sub_eq_zero.mp hkk
    rw [e1, hk_eq, this]
  · exfalso; apply hb
    have : b = (k - k')⁻¹ * (k' - a) := by
      rw [← e3, ← mul_assoc, inv_mul_cancel₀ hkk, one_mul]
    rw [this]
    exact K.mul_mem (K.inv_mem (K.sub_mem hk hk')) (K.sub_mem hk' ha)

theorem main : A.Statement.{u} := by
  intro D _ K h
  by_cases htop : K = ⊤
  · exact Or.inr htop
  left
  obtain ⟨x, hx⟩ : ∃ x : D, x ∉ K := by
    by_contra hcon
    exact htop (eq_top_iff.mpr fun d _ => by by_contra hd; exact hcon ⟨d, hd⟩)
  intro a ha
  rw [SetLike.mem_coe] at ha
  rw [Semigroup.mem_center_iff]
  intro g
  by_cases hg : g ∈ K
  · have hxg : x + g ∉ K := fun hm => hx (by simpa using K.sub_mem hm hg)
    have h1 := comm_of_not_mem K h ha hx
    have h2 := comm_of_not_mem K h ha hxg
    rw [add_mul, mul_add, h1] at h2
    exact add_left_cancel h2
  · exact comm_of_not_mem K h ha hg

end TuriMath.CartanBrauerHua
