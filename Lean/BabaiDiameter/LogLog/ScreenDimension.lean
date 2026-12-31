import BabaiDiameter.LogLog.ScreenDensity
import BabaiDiameter.Tensor.Gram

/-! A trace bound for the Gram matrix rules out a regular test set
with a fixed coefficient gap in small dimension. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix HS Moments
open scoped ComplexOrder MatrixOrder

open BabaiDiameter.Testing (Scale)
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R b α t : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {v y : Matrix I I ℂ} {u : Settings α} {μ ν : Law G}

open Posterior Conjugacy

omit [Group G] [DecidableEq I] in
theorem gram {A : Finset G} (a : A.Nonempty) (f : G → Matrix I I ℂ)
    (unit : ∀ x ∈ A, (f x).frobeniusNorm = 1) :
    1 ≤ (Fintype.card I:ℝ)^2 * corr (unifOn A a) f 2 := by
  let Z : Matrix (I × I) A ℂ := Matrix.of fun i x => HS.vec (f x) i
  have entry (x y : A) : (Zᴴ*Z) x y = pair (f x) (f y) := by rw [← vec_ip]; rfl
  have diag (x : A) : (Zᴴ*Z) x x = 1 := by rw [entry,pair_self,unit x x.property]; simp
  have rank : ((Zᴴ*Z).rank:ℝ) ≤ (Fintype.card I:ℝ)^2 := by
    norm_cast
    rw [sq,← Fintype.card_prod]
    exact (rank_mul_le_right ..).trans (rank_le_card_height _)
  have tr := (BabaiDiameter.Tensor.trace (isHermitian_conjTranspose_mul_self Z) diag).trans
    (mul_le_mul_of_nonneg_right rank (sq_nonneg _))
  have p : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr a)
  rw [Fintype.card_coe,frobeniusNorm_sq] at tr
  simp only [entry] at tr
  rw [corr_eq,Law.ex_prod]
  simp only [ex_unifOn,← Finset.sum_div,← mul_div_assoc]
  rw [le_div_iff₀ p,le_div_iff₀ p,one_mul,← sq]
  rw [← Finset.sum_coe_sort]
  simp_rw [← Finset.sum_coe_sort A (fun b => ‖pair (f _) (f b)‖^2)]
  exact tr

theorem Estimate.dimension (e : Estimate T M v (exp (-(2*s.W))) b) :
    exp s.W < Fintype.card I := by
  let A := T.data.ν
  let f := fun g => M g * v
  let p := (1+s.ζ)*exp (-(2*s.W))
  have zp := s.zp
  have pp : 0 < p := by unfold p; positivity
  have up : corr A f (4*s.n) ≤ p^(4*s.n) :=
    e.plain_corr zero_le_one (by linarith only [T.outer]) T.ν_support.subset
      (T.ν_mass.mono (s.full.trans s.diffuse))
  have mean : corr A f 2 ≤ p^2 := by
    rw [corr_eq] at up ⊢
    apply moment_mean _ (j := 2*s.n) (by have := s.np; omega) (sq_nonneg _)
      (fun _ _ => sq_nonneg _)
    simp only [← pow_mul,show 2*(2*s.n) = 4*s.n by omega]
    exact up
  have lower : 1 ≤ (Fintype.card I:ℝ)^2*corr A f 2 :=
    gram T.data.a f (fun x hx => (e.model.laws.act (T.base_dom hx) _).trans e.unit)
  by_contra! hn
  have e2 := lower.trans (mul_le_mul_of_nonneg_left mean (sq_nonneg _))
  have lt : (Fintype.card I:ℝ)*p < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn pp.le)
    unfold p
    rw [mul_left_comm,← exp_add,show s.W + -(2*s.W) = -s.W by ring,exp_neg,
      ← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp s.W,s.wp,s.zs]
  rw [← mul_pow] at e2
  exact e2.not_gt (pow_lt_one₀ (by positivity) lt (by decide))

end BabaiDiameter.LogLog.Screen
