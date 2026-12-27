import BabaiDiameter.Uniform.Card

/-! The order of a classical group grows at most quadratically in rank on a logarithmic scale. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

open CFSG.Open Models

theorem order {T : Type} [Group T] {t : StatedLieTag} (cl : Classical t)
    (h : StatedClassicalModel T t n p f) : Nat.card T ≤ (p^f)^(9*n^2) := by
  rcases cl with rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,K,_,_,c,⟨e⟩⟩ := h
    exact cap e c (by simp; omega)
  · obtain ⟨⟨hp,_,_⟩,K,_,_,c,⟨e⟩⟩ := h
    have eq := projective e
    rw [c,Fintype.card_fin,← pow_mul] at eq
    exact eq.trans (Nat.pow_le_pow_right (Nat.pow_pos hp.pos) (by omega))
  · obtain ⟨_,K,_,_,c,⟨e⟩⟩ := h
    exact cap e c (by simp; omega)
  · obtain ⟨⟨_,_,hn,_⟩,K,_,_,c,⟨e⟩⟩ := h
    exact cap e c (by simp; change 3 ≤ n at hn; omega)
  · obtain ⟨_,K,_,_,c,⟨e⟩⟩ := h
    exact cap e c (by simp; omega)
  · obtain ⟨⟨_,_,hn⟩,K,_,_,c,b,u,_,⟨e⟩⟩ := h
    exact cap e c (by simp; change 4 ≤ n at hn; omega)

end BabaiDiameter.Uniform
