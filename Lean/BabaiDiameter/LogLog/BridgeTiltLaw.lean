import BabaiDiameter.LogLog.BridgeTiltProxy

/-! One full-support law simultaneously controls all centered vector columns. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Tilting
variable {ι : Type} [Fintype ι] (μ : Law ι)

theorem pr_sum (A : Finset ι) :
    μ.pr (fun i => i ∈ A) = ∑ i ∈ A, μ.mass i := by
  classical
  rw [μ.pr_eq,μ.ex_eq_sum_mass]
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  congr 1
  ext i
  simp

theorem pr_bound {x : ℝ} (h : ∀ i, μ.mass i ≤ x) (A : Finset ι) :
    μ.pr (fun i => i ∈ A) ≤ (A.card:ℝ)*x := by
  rw [pr_sum]
  have b := Finset.sum_le_sum (s := A) (fun i _ => h i)
  simpa only [Finset.sum_const,nsmul_eq_mul] using b

theorem size {x : ℝ} (h : ∀ i, μ.mass i ≤ exp x/(Fintype.card ι:ℝ)) (A : Finset ι)
    (hp : 1/2 ≤ μ.pr (fun i => i ∈ A)) :
    A.Nonempty ∧ log (Fintype.card ι:ℝ)-x-log 2 ≤ log (A.card:ℝ) := by
  have : Nonempty ι := μ.nonempty
  have n : 0 < (Fintype.card ι:ℝ) := by positivity
  have b := hp.trans (pr_bound μ h A)
  rw [← mul_div_assoc,le_div_iff₀ n] at b
  have c : exp (log (Fintype.card ι:ℝ)-x-log 2) ≤ (A.card:ℝ) := by
    rw [exp_sub,exp_sub,exp_log n,exp_log (by norm_num : (0:ℝ) < 2),
      div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ (exp_pos _)]
    linarith only [b]
  have p := (exp_pos _).trans_le c
  exact ⟨Finset.card_pos.mp (Nat.cast_pos.mp p),(le_log_iff_exp_le p).mpr c⟩

end Tilting

theorem tilt_law {d : ℕ} {ι κ : Type} [Nonempty ι] [Fintype ι] [Fintype κ]
    (a : κ → ι → E d) {K τ : ℝ} (bound : ∀ i, ∑ j, ‖a j i‖^2 ≤ K) (tp : 0 < τ) :
    ∃ μ : Law ι, (∀ i, 0 < μ.mass i ∧ μ.mass i ≤ Real.exp (K/τ)/(Fintype.card ι:ℝ)) ∧
      (∀ A : Finset ι, 1/2 ≤ μ.pr (fun i => i ∈ A) →
        A.Nonempty ∧ Real.log (Fintype.card ι:ℝ)-K/τ-Real.log 2 ≤ Real.log (A.card:ℝ)) ∧
      ∀ j, Proxy μ (fun i => a j i - ∑ l, μ.mass l • a j l) (τ/2) := by
  obtain ⟨m,best⟩ := Tilting.maximize a bound tp
  have h := Tilting.mass_bound a bound tp best
  refine ⟨Tilting.law a τ m,h,Tilting.size _ (fun i => (h i).2),fun j => ?_⟩
  have k := Tilting.proxy a tp best j
  rw [k.centered_at]
  exact k

end BabaiDiameter.LogLog.Bridge
