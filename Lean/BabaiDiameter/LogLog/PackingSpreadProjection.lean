import BabaiDiameter.LogLog.PackingPrediction

/-! The permutation predictor is doubly stochastic and has the conditional mean property. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

namespace Spread
variable {G I : Type} [Group G] (p : G →* Equiv.Perm I) (μ : Law G) (S : Finset I)

def record (x : G) : S → I := fun i => p x i.val

theorem record_eq {x y : G} :
    record p S x = record p S y ↔ ∀ i ∈ S, p x i = p y i := by
  constructor
  · exact fun h i hi => congrFun h ⟨i,hi⟩
  · exact fun h => funext fun i => h i.val i.property

theorem prediction_record (x : G) (i j : I) :
    prediction p μ S x i j =
      (μ.cond (fun y => record p S y = record p S x)).pr (fun y => p y i = j) := by
  simp only [prediction,record_eq]

theorem prediction_eq {x y : G} (h : record p S x = record p S y) :
    prediction p μ S x = prediction p μ S y := by
  funext i j
  rw [prediction_record,prediction_record,h]

theorem average (i j : I) (h : G → ℝ)
    (const : ∀ x y, record p S x = record p S y → h x = h y) :
    μ.ex (fun x => prediction p μ S x i j * h x) =
      μ.ex (fun x => if p x i = j then h x else 0) := by
  have eq := μ.ex_ex_cond (record p S) (fun _ y => if p y i = j then h y else 0)
  rw [Law.ex_map] at eq
  rw [← eq]
  apply μ.ex_congr_support
  intro x hx
  rw [prediction_record,Law.pr_eq,← Law.ex_mul_const]
  apply Law.ex_congr_support
  intro y hy
  have e := ((Law.mem_support_cond (Law.pr_fiber_pos (record p S) hx)).mp hy).2
  rw [const y x e,ite_mul,one_mul,zero_mul]

variable [Fintype I]

theorem row (x : G) (i : I) : ∑ j, prediction p μ S x i j = 1 := by
  let ν := μ.cond (fun y => record p S y = record p S x)
  simpa only [prediction_record,Law.pr_true,and_true] using
    (ν.pr_eq_sum_fiber (fun _ => True) (fun y => p y i)).symm

theorem col (x : G) (j : I) : ∑ i, prediction p μ S x i j = 1 := by
  let ν := μ.cond (fun y => record p S y = record p S x)
  have eq (i : I) : prediction p μ S x i j = ν.pr (fun y => (p y).symm j = i) := by
    rw [prediction_record]
    exact ν.pr_congr fun y => by rw [Equiv.symm_apply_eq,eq_comm]
  simpa only [eq,Law.pr_true,and_true] using
    (ν.pr_eq_sum_fiber (fun _ => True) (fun y => (p y).symm j)).symm

def square (F : I → I → ℝ) := ∑ i, ∑ j, F i j ^ 2

def power (σ : Law (Finset I)) := σ.ex fun T => μ.ex fun x => square (prediction p μ T x)

theorem power_nonneg (σ : Law (Finset I)) : 0 ≤ power p μ σ :=
  σ.ex_nonneg _ fun _ => μ.ex_nonneg _ fun _ =>
    sum_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem power_le (σ : Law (Finset I)) : power p μ σ ≤ Fintype.card I := by
  apply σ.ex_le_const
  intro T
  apply μ.ex_le_const
  intro x
  have le (i : I) : ∑ j, prediction p μ T x i j ^ 2 ≤ 1 := by
    rw [← row p μ T x i]
    exact sum_le_sum fun j _ => pow_le_of_le_one (Law.pr_nonneg _ _)
      (Law.pr_le_one _ _) (by decide)
  exact (sum_le_sum (s := univ) (fun i _ => le i)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul,mul_one])

end Spread

end BabaiDiameter.LogLog.Packing
