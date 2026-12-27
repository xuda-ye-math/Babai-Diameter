import BabaiDiameter.Models.Branch
import BabaiDiameter.Orders.Standard
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalOddOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalPlusOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalMinusOuterOrder

/-! A single bound on the outer index for the classical tags. -/
set_option autoImplicit false
namespace BabaiDiameter.Models
open Orders CFSG.Open CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter
variable {G : Type} [Group G] [Fintype G] {n p f : ℕ}

omit [Fintype G] in
theorem form_outer {a w : ℕ} (hf : 1 ≤ f) (hn : 4 ≤ n) (wa : 0 < w) (wb : w ≤ 6)
    (ord : (FactorAction.inn G).index ∣ Nat.gcd 4 a * f * w) : Outer G n f := by
  have gd : 0 < Nat.gcd 4 a := Nat.gcd_pos_of_pos_left _ (by decide)
  apply (Nat.le_of_dvd (by positivity) ord).trans
  calc
    _ ≤ 4*f*6 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.gcd_le_left _ (by decide))) wb
    _ = 24 * f := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))

theorem outer {t : StatedLieTag} (cl : Classical t) (h : StatedClassicalModel G t n p f) :
    Outer G n f := by
  have hf : 1 ≤ f := h.1.2.1
  rcases cl with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (of_linear h).2
  · exact (of_unitary h).2
  · exact (of_symplectic h).2
  · have hn : 3 ≤ n := h.1.2.2.1
    exact (Nat.le_of_dvd (by positivity : 0 < 2*f) (card_outer_dvd_of_pOmegaOdd G h)).trans
      (Nat.mul_le_mul_right _ (by omega))
  · apply form_outer hf h.1.2.2 _ _ (card_outer_dvd_of_pOmegaPlus G h)
    · split <;> decide
    · split <;> decide
  · exact form_outer hf h.1.2.2 (by decide) (by decide) (card_outer_dvd_of_pOmegaMinus G h)

end BabaiDiameter.Models
