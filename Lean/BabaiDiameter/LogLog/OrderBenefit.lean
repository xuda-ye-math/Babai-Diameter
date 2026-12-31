import BabaiDiameter.LogLog.OrderMixture
import BabaiDiameter.LogLog.CycleScalar

/-! The two edge precisions create a positive information deficit for
a family of distinct pairs of endpoints. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Real Matrix Gauss MeasureTheory
open scoped Classical ComplexOrder MatrixOrder

variable {G I J Λ : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Λ] {K F d : ℝ} {t : ℕ}

theorem factorial_room (big : 10^30 ≤ K) (large : K^80 ≤ F) :
    100 ≤ K ∧ 100*K^40 ≤ F := by
  have s : 100 ≤ K := by linarith only [big]
  have a : 1 ≤ K := by linarith only [s]
  have m := s.trans (le_self_pow₀ a (by decide : 40 ≠ 0))
  refine ⟨s,(mul_le_mul_of_nonneg_right m (pow_nonneg (zero_le_one.trans a) _)).trans ?_⟩
  rw [← pow_add]
  exact large

theorem frequency (big : 10^30 ≤ K) (large : K^80 ≤ F) :
    exp (-(F/3)) ≤ 1/K^40 := by
  obtain ⟨s,h⟩ := factorial_room big large
  have k : 0 < K := by linarith only [s]
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith only [h,add_one_le_exp (F/3),pow_pos k 40])

theorem edge_log (tl : 2 ≤ t) : 1 ≤ log (2*t:ℝ) := by
  have x : (2:ℝ) ≤ t := by exact_mod_cast tl
  have e := log_le_log (by norm_num : 0 < (2:ℝ)^2)
    (by linarith only [x] : (2:ℝ)^2 ≤ 2*t)
  rw [log_pow,Nat.cast_ofNat] at e
  linarith only [e,log_two_gt_d9]

theorem envelope (dp : 0 ≤ d) (tl : 2 ≤ t) (r : d*log (2*t:ℝ) ≤ F/10^4) :
    2*d ≤ F ∧ 100*d*log (2*t:ℝ) ≤ F/32 :=
  by constructor <;> linarith only [r,dp,mul_le_mul_of_nonneg_left (edge_log tl) dp]

theorem gain_conflict (big : 10^30 ≤ K) (large : K^80 ≤ F) (dp : 0 ≤ d)
    (tl : 2 ≤ t) (tu : (t:ℝ) ≤ K)
    (low : F/10^5 ≤ d*log (2*t:ℝ)) (high : d*log (2*t:ℝ) ≤ F/10^4)
    (too : d*log (2*t:ℝ)/t ≤ (F/(10^12*t)+1) + 2*d/K^2) : False := by
  have p : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have kp : 0 < K := p.trans_le tu
  have fp : 0 < F := (pow_pos kp _).trans_le large
  have b : 10^30 ≤ K := big
  have a := (envelope dp tl high).1
  have e : 2*d/K^2*t ≤ F/10^30 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (sq_pos_of_pos kp) (by positivity)]
    calc
      _ = 2*d*((t:ℝ)*10^30) := by ring
      _ ≤ _ := mul_le_mul a ((mul_le_mul tu b (by positivity) kp.le).trans_eq (sq _).symm)
        (by positivity) fp.le

  have m : (t:ℝ)*10^30 ≤ F :=
    ((mul_le_mul tu b (by positivity) kp.le).trans_eq (sq _).symm).trans
      ((pow_le_pow_right₀ (by linarith only [big] : 1 ≤ K) (by decide)).trans large)
  have f : F/(10^12*t)*t = F/10^12 := by field_simp
  linarith only [low,(div_le_iff₀ p).mp too,m,f,e,fp]

theorem benefit (μ : Law Λ) (X H : Λ → G)
    (A : Λ → Matrix (J ⊕ J) (J ⊕ J) ℂ) (T : G → Matrix (J ⊕ J) (J ⊕ J) ℂ)
    (B : Finset G) (eq : F = log (B.card:ℝ))
    (big : 10^30 ≤ K) (large : K^80 ≤ F) (tl : 2 ≤ t) (tu : (t:ℝ) ≤ K)
    (low : F/10^5 ≤ (Fintype.card J:ℝ)*log (2*t:ℝ))
    (high : (Fintype.card J:ℝ)*log (2*t:ℝ) ≤ F/10^4)
    (uniform : ∀ i, μ.mass i = 1/(Fintype.card Λ:ℝ))
    (inj : Function.Injective (fun i => (H i,H i*(X i)⁻¹)))
    (endpoints : ∀ i, H i ∈ B ∧ H i*(X i)⁻¹ ∈ B)
    (loss : 2*F-log (Fintype.card Λ:ℝ) ≤ F/(10^12*t)+1)
    (pd : ∀ i, (A i).PosDef) (tp : ∀ z, (T z).PosDef)

    (rise : ∀ i, (Fintype.card J:ℝ)*log (2*t:ℝ)/t ≤ Quantum.cost (A i) 1 -
      Quantum.cost (A i) (T (H i)) - Quantum.cost (A i) (T (H i*(X i)⁻¹)))
    (mix : obs μ A (fun z => log (like μ A z)) ≤ 2*(Fintype.card J:ℝ)/K^2) : False := by
  have a := gain μ A H (fun i => H i*(X i)⁻¹) inj B endpoints pd T tp uniform
  rw [← eq] at a
  apply gain_conflict big large (Nat.cast_nonneg _) tl tu low high
  refine le_trans ?_ (a.trans (add_le_add loss mix))
  exact μ.const_le_ex rise

end BabaiDiameter.LogLog.Orders
