import BabaiDiameter.HS.Moment
import BabaiDiameter.HS.Action

/-! Comparing two predictors against the same conditional mean. -/
set_option autoImplicit false
namespace BabaiDiameter.Compare
open Matrix HS Posterior
variable {I J α β δ : Type*} [Fintype I] [Fintype J]

noncomputable def gain (A B : Matrix I J ℂ) :=
  4*dot A B - B.frobeniusNorm^2

noncomputable def score (A B C : Matrix I J ℂ) :=
  gain A B + gain A C - 2*dot B C

theorem score_le (A B C : Matrix I J ℂ) : score A B C ≤ 4*A.frobeniusNorm^2 := by
  have eq : dot ((2:ℝ) • A) (B+C) = 2*(dot A B + dot A C) := by
    simp only [dot,pair,conjTranspose_smul,star_trivial,Matrix.smul_mul,trace_smul,
      Complex.smul_re,smul_eq_mul,Matrix.mul_add,trace_add,Complex.add_re,mul_add]
  have nn := sq_nonneg (((2:ℝ) • A)-(B+C)).frobeniusNorm
  rw [HS.sub_sq,eq,HS.add_sq,frobeniusNorm_real_smul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at nn
  unfold score gain
  linarith only [nn]

theorem ex_score (μ : Law α) (f : α → Matrix I J ℂ) (B C : Matrix I J ℂ) :
    μ.ex (fun a => score (f a) B C) = score (avg μ f) B C := by
  simp only [score,gain,Law.ex_sub,Law.ex_add,Law.ex_const,Law.ex_const_mul,avg_dot]

theorem predictor (μ : Law α) (U : α → β) (Z : α → δ)
    (v : β → Matrix I J ℂ) (f g : δ → Matrix I J ℂ) {b : ℝ}
    (h : (μ.map Z).ex (fun z => (avg (samples μ U Z z) v).frobeniusNorm^2) ≤ b) :
    μ.ex (fun a => score (v (U a)) (f (Z a)) (g (Z a))) ≤ 4*b := by
  rw [← sample_ex μ U Z (fun z y => score (v y) (f z) (g z))]
  simp only [ex_score]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
  rw [← Law.ex_const_mul]
  exact Law.ex_mono _ fun _ => score_le _ _ _

theorem score_invariant [DecidableEq I] {M : Matrix I I ℂ} (unit : M ∈ unitaryGroup I ℂ)
    (A B C : Matrix I J ℂ) : score (M*A) (M*B) (M*C) = score A B C := by
  simp only [score,gain,dot_cancel unit,isometry unit]

theorem score_close {A B C B' C' : Matrix I J ℂ} {ε : ℝ}
    (a : A.frobeniusNorm ≤ 1) (b : B.frobeniusNorm ≤ 1) (c : C.frobeniusNorm ≤ 1)
    (be : B'.frobeniusNorm = B.frobeniusNorm) (ce : C'.frobeniusNorm = C.frobeniusNorm)
    (bd : (B-B').frobeniusNorm ≤ 2*ε) (cd : (C-C').frobeniusNorm ≤ 2*ε) :
    score A B C ≤ score A B' C' + 24*ε := by
  have p := (le_abs_self _).trans (dot_lip (A := A) (D := B') b a)
  have q := (le_abs_self _).trans (dot_lip (A := A) (D := C') c a)
  have r := (neg_le_abs _).trans (dot_lip (A := B) (D := C') c (be.le.trans b))
  rw [sub_self,frobeniusNorm_zero] at p q
  unfold score gain
  rw [be,ce]
  linarith only [p,q,r,bd,cd]

end BabaiDiameter.Compare
