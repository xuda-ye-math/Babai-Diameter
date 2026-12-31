import BabaiDiameter.LogLog.GaussGainPairs

/-! Two-reference comparison of the posterior entropy at each observation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss.Gain
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

variable {G : Type} (H Y : Λ → G) (inj : Function.Injective (fun i => (H i,Y i)))
    (B : Finset G) (endpoints : ∀ i, H i ∈ B ∧ Y i ∈ B)

theorem posterior_uniform (uniform : ∀ i, μ.mass i = 1/(Fintype.card Λ:ℝ))
    (z : E I) (i : Λ) :
    0 < (posterior μ A z).mass i ∧
    log ((posterior μ A z).mass i) =
      ll (A i) z - log (Fintype.card Λ:ℝ) - log (like μ A z) := by
  have n : 0 < (Fintype.card Λ:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have l := like_pos μ A z
  have w := div_pos zero_lt_one n
  rw [post_mass,uniform]
  refine ⟨div_pos (mul_pos w (exp_pos _)) l,?_⟩
  rw [Real.log_div (mul_pos w (exp_pos _)).ne' l.ne',
    log_mul w.ne' (exp_pos _).ne',log_exp,Real.log_div one_ne_zero n.ne',log_one]
  ring

theorem rescale {u n s t q : ℝ} (up : 0 < u) (np : 0 < n) (sp : 0 < s)
    (h : t + (q + log u) ≤ 2*log s) :
    u*t ≤ ((2*log n-q-2)*u + u*log u) + 2*(s/n) := by
  have e := Flow.kl_point up (div_pos sp np)
  rw [Real.log_div sp.ne' np.ne'] at e
  linarith only [e,mul_le_mul_of_nonneg_left h up.le]

def reference (B : Finset G) (T : G → Matrix I I ℂ) (z : E I) : ℝ :=
  (∑ g ∈ B, exp (ll (T g)⁻¹ z)) / B.card

include inj endpoints in
theorem bound (T : G → Matrix I I ℂ) (uniform : ∀ i, μ.mass i = 1/(Fintype.card Λ:ℝ))
    (z : E I) :
    like μ A z * (posterior μ A z).ex (fun i => benefit (A i) (T (H i)) (T (Y i)) z) ≤
    ((2*log (B.card:ℝ)-log (Fintype.card Λ:ℝ)-2)*like μ A z +
      like μ A z*log (like μ A z)) + 2*reference B T z := by
  have ne := labels_nonempty H Y B endpoints μ
  have n : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
  have sp : 0 < ∑ g ∈ B, exp (ll (T g)⁻¹ z) := Finset.sum_pos (fun _ _ => exp_pos _) ne
  have post := posterior_uniform μ A uniform z
  apply rescale (like_pos μ A z) n sp
  refine le_trans ?_ (pair_entropy H Y inj B endpoints (posterior μ A z)
    (fun i => (post i).1) (fun g => ll (T g)⁻¹ z))
  rw [← Law.ex_const (posterior μ A z) (log (Fintype.card Λ:ℝ)+log (like μ A z)),
    ← Law.ex_add]
  apply le_of_eq
  refine Law.ex_congr _ fun i => ?_
  rw [benefit,(post i).2]
  ring

end BabaiDiameter.LogLog.Gauss.Gain
