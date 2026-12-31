import BabaiDiameter.LogLog.GaussGain
import BabaiDiameter.LogLog.GaussFlow
import BabaiDiameter.LogLog.OrderPairs

/-! A small collision probability bounds the mean conditional covariance
and hence the divergence of the entire observation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Real Matrix Gauss MeasureTheory
open scoped Classical ComplexOrder MatrixOrder

variable {G I J Λ : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Λ] {K F d : ℝ} {t : ℕ}

theorem collision_cost (big : 10^30 ≤ K) (dp : 0 ≤ d) :
    d*K^8*(1/K^40 + 1/K^40) ≤ 2*d/K^18 := by
  have p : 1 ≤ K := by linarith only [big]
  have kp := zero_lt_one.trans_le p
  rw [← add_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 2*d*K^(8+18:ℕ) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p (by decide)) (by positivity)

theorem expect (μ : Law Λ) (A : Λ → Matrix I I ℂ) (P : Λ → Λ → Prop)
    (f : E I → ℝ) (fn : ∀ z, 0 ≤ f z) {a b : ℝ}
    (bound : ∀ z, f z ≤ a*(b+Gain.collision μ A P z)) :
    obs μ A f ≤ a*(b+obs μ A (Gain.collision μ A P)) := by
  unfold obs
  rw [← μ.ex_const b,← μ.ex_add,← μ.ex_const_mul]
  apply μ.ex_mono
  intro i
  have m := Gain.collision_int μ A P (A i)
  have c : Integrable (fun _ : E I => b) (Gauss.law (A i)) := integrable_const _
  have le := integral_mono_of_nonneg (Filter.Eventually.of_forall fn)
    ((c.add m).const_mul a) (Filter.Eventually.of_forall bound)
  simpa only [Pi.add_apply,integral_const_mul,integral_add c m,integral_const,
    probReal_univ,one_smul] using le

def conflict (t : ℕ) (X H : Λ → G) (i j : Λ) : Prop :=
  ∃ z, Listed t (X i) (H i) z ∧ Listed t (X j) (H j) z

omit [Fintype Λ] in
theorem infrequent (big : 10^30 ≤ K) (large : K^80 ≤ F) (tu : (t:ℝ) ≤ K)
    (μ : Law Λ) (X H : Λ → G)
    (sparse : ∀ z, μ.pr (fun i => Listed t (X i) (H i) z) ≤ 2*exp (-(F/3))) :
    ∀ i, μ.pr (conflict t X H i) ≤ exp (-(F/5)) := by
  intro i
  have e := union_bound μ X H (P:=fun _ => True) (fun z _ => sparse z)
    (by positivity) (X i) (H i)
  have k : 100 ≤ K := by linarith only [big]
  have f := (pow_le_pow_right₀ (by linarith only [k] : 1 ≤ K) (by decide : 2 ≤ 80)).trans large
  simp only [true_and] at e
  refine e.trans ?_
  have b : 8*(t:ℝ) ≤ exp (F/3-F/5) := by
    nlinarith only [tu,k,f,add_one_le_exp (F/3-F/5)]
  have h := mul_le_mul_of_nonneg_right b (exp_pos (-(F/3))).le
  rw [← exp_add,show F/3-F/5+ -(F/3)= -(F/5) by ring] at h
  linarith only [h]

theorem mixture (μ : Law Λ) (X H : Λ → G) (A : Λ → Matrix (J ⊕ J) (J ⊕ J) ℂ)
    (big : 10^30 ≤ K) (large : K^80 ≤ F) (tu : (t:ℝ) ≤ K)
    (dim : 2*(Fintype.card J:ℝ) ≤ F) (pd : ∀ i, (A i).PosDef)
    (lo : ∀ i, (1/K^4) • (1:Matrix (J ⊕ J) (J ⊕ J) ℂ) ≤ A i)
    (hi : ∀ i, A i ≤ (1000*K) • (1:Matrix (J ⊕ J) (J ⊕ J) ℂ))
    (costs : ∀ i, Quantum.cost (A i) 1 ≤ F/32)
    (sparse : ∀ z, μ.pr (fun i => Listed t (X i) (H i) z) ≤ 2*exp (-(F/3)))
    (mean : ∀ ν : Law Λ, (∑ i, ν.mass i • (A i - 1)).frobeniusNorm^2 ≤
      (Fintype.card J:ℝ)*K^8*(1/K^40 + ν.ex (fun i => ν.pr (conflict t X H i)))) :
    obs μ A (fun z => log (like μ A z)) ≤ 2*(Fintype.card J:ℝ)/K^2 := by
  have eq : (Fintype.card (J ⊕ J):ℝ) = 2*Fintype.card J := by
    rw [Fintype.card_sum,Nat.cast_add,two_mul]

  have e := overlap μ A big large (eq.le.trans dim) pd hi costs _
    (infrequent big large tu μ X H sparse)
  rw [← eq]
  apply flow μ A big pd lo hi
  rw [eq]
  refine (expect μ A (conflict t X H) _ (fun _ => sq_nonneg _)
    (fun z => mean (posterior μ A z))).trans ?_
  apply le_trans _ (collision_cost big (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl e) (by positivity)

end BabaiDiameter.LogLog.Orders
