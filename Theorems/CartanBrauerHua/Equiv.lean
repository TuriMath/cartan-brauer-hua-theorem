import Theorems.CartanBrauerHua.A
import Theorems.CartanBrauerHua.B

namespace TuriMath.CartanBrauerHua

universe u

/-- A and B are equivalent: unbundled hypotheses/conclusions vs `Subfield`/`Set.center`/`⊤`. -/
theorem equiv : A.Statement.{u} ↔ B.Statement.{u} := by
  constructor
  · intro h D _ K h0 h1 hadd hneg hmul hinv hconj
    let S : Subfield D :=
      { carrier := K, zero_mem' := h0, one_mem' := h1, add_mem' := fun ha hb => hadd _ ha _ hb,
        neg_mem' := fun ha => hneg _ ha, mul_mem' := fun ha hb => hmul _ ha _ hb,
        inv_mem' := fun a ha => by
          by_cases h : a = 0
          · simp [h, h0]
          · exact hinv a ha h }
    rcases h D S hconj with hc | ht
    · left
      intro k hk d
      exact ((Semigroup.mem_center_iff.mp (hc hk)) d).symm
    · right
      intro d
      have : d ∈ S := by rw [ht]; exact Subfield.mem_top d
      exact this
  · intro h D _ K hconj
    rcases h D (K : Set D) K.zero_mem K.one_mem (fun a ha b hb => K.add_mem ha hb)
      (fun a ha => K.neg_mem ha) (fun a ha b hb => K.mul_mem ha hb)
      (fun a ha _ => K.inv_mem ha) hconj with hc | ht
    · left
      intro k hk
      exact Semigroup.mem_center_iff.mpr (fun g => (hc k hk g).symm)
    · right
      exact eq_top_iff.mpr fun d _ => ht d

end TuriMath.CartanBrauerHua
