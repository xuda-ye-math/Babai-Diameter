import BabaiDiameter.Detection.Mass

/-! The lower bound on displacement survives correction on a subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}
open Matrix Blocks Detection Diagonal
variable {I : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {s Y X k b : ℝ}

variable {D : Subgroup G} {F : BallSystem G}

theorem error (h : Chart F s Y M) {A : Matrix I I ℂ} (t : A.opNorm ≤ 4*tiny Y 1000) :
    A.frobeniusNorm ≤ 1/2 := by
  have c : Real.sqrt (Fintype.card I) ≤ Y :=
    (Real.sqrt_le_iff.mpr ⟨h.Ypos.le,h.size.trans (le_self_pow₀ h.one (by decide))⟩)
  have a := absorb h.one (show 4 ≤ Y by linarith only [h.large]) (by decide : 2 < 1000)
  have k := mul_le_mul_of_nonneg_left (t.trans a) (Real.sqrt_nonneg (Fintype.card I))
  apply (frobeniusNorm_le_opNorm_mul_sqrt_card A).trans
  rw [mul_comm]
  apply (k.trans (absorb h.one c (by decide : 1 < 2))).trans
  exact (tiny_one h.one (by decide)).trans (one_div_le_one_div_of_le (by norm_num) h.two)

theorem lower (h : Chart F s Y M) (p : Lower F s Y M b)
    {σ : UnitaryRep D I} {x : D} (m : Within F s Y 200 x.val) (n : x ≠ 1)
    (t : (σ x-M x).opNorm ≤ 4*tiny Y 1000) :
    b ≤ 4 * (σ x-1).frobeniusNorm^2 := by
  have c := error h t
  rw [frobeniusNorm_sub_comm] at c
  have u := (frobeniusNorm_sub_le_add_sub (M x) (σ x) 1).trans (add_le_add_left c _)
  have v := p.move _ m (fun e => n (Subtype.ext e))
  nlinarith only [v,p.large,pow_le_pow_left₀ (frobeniusNorm_nonneg _) u 2,
    sq_nonneg ((σ x-1).frobeniusNorm - 1/2)]

end BabaiDiameter.Summands
