import BabaiDiameter.LogLog.SlenderGram
import BabaiDiameter.LogLog.SlenderTable
import BabaiDiameter.LogLog.SlenderRank

/-! Two-sided control of the commutator of the lifted projection. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Fine
variable {s : Scales} {x : Stage s}

theorem intertwine {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (W : Matrix J I ℂ) (iso : Wᴴ*W = 1) (A : Matrix J J ℂ) (B : Matrix I I ℂ)
    {b : ℝ} (le : (A*W-W*B).frobeniusNorm ≤ b)
    (inv : (Aᴴ*W-W*Bᴴ).frobeniusNorm ≤ b) :
    (A*(W*Wᴴ)-W*Wᴴ*A).frobeniusNorm ≤ b+b := by
  have co : Wᴴ*(Wᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose,iso]
  apply (frobeniusNorm_sub_le_add_sub _ (W*B*Wᴴ) _).trans
  refine add_le_add ?_ ?_
  · rwa [←Matrix.mul_assoc,←Matrix.sub_mul,frobeniusNorm_mul_coisometry _ co]
  · rw [Matrix.mul_assoc W B,Matrix.mul_assoc W Wᴴ A,
      ← Matrix.mul_sub,frobeniusNorm_isometry_mul iso,frobeniusNorm_sub_comm,
      ←frobeniusNorm_conjTranspose,conjTranspose_sub,conjTranspose_mul,
      conjTranspose_mul,conjTranspose_conjTranspose]
    exact inv

theorem precision (s : Scales) {c : ℝ} (nn : 0 ≤ c) :
    10*c/(s.R:ℝ)^250 + 10*c/(s.R:ℝ)^250 ≤ c/(s.R:ℝ)^240 := by
  have high : 20 ≤ (s.R:ℝ) := by
    linarith only [Active.rad_large s,add_one_le_exp ((10:ℝ)^6)]
  have h : 20 ≤ (s.R:ℝ)^10 := high.trans (le_self_pow₀ s.R1 (by decide))
  have rp := s.Rp
  rw [←add_div,div_le_div_iff₀ (by positivity) (by positivity),
    show (250:ℕ) = 10+240 by decide,pow_add,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg rp.le _)
  linarith only [mul_le_mul_of_nonneg_left h nn]

theorem almost (a : Segment x) (y : x.f.Q) (hy : y ∈ x.balls.sets s.R) :
    (a.U y*(a.W*a.Wᴴ)-a.W*a.Wᴴ*a.U y).frobeniusNorm ≤ √x.base/(s.R:ℝ)^240 := by
  apply le_trans _ (precision s (sqrt_nonneg _))
  apply intertwine a.W a.iso (a.U y) (a.M y) (a.near _ hy)
  rw [Quantum.Plateau.unit_inv a.uni,←a.localModel.adjoint y hy]
  exact a.near _ (x.balls.inv hy)

end Fine

end BabaiDiameter.LogLog.Bridge.Segment
