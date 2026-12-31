import BabaiDiameter.LogLog.PackingSpreadVariance
import BabaiDiameter.LogLog.PackingSmallCore

/-! Conditioning the final letter costs only the entropy of the recorded images. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

namespace Spread
variable {G I : Type} [Group G] (p : G →* Equiv.Perm I)
  (ν : Law G) (S : Finset I)

def loss (y : G) := -log ((ν.map (record p S)).mass (record p S y))

def redraw (y : G) := ν.cond (fun z => record p S z = record p S y)

theorem redraw_mean (f : G → ℝ) : ν.ex (fun y => (redraw p ν S y).ex f) = ν.ex f := by
  simpa only [redraw,Law.ex_map] using ν.ex_ex_cond (record p S) (fun _ => f)

theorem redraw_agrees {y z : G} (hy : y ∈ ν.support) (hz : z ∈ (redraw p ν S y).support) :
    record p S z = record p S y :=
  ((Law.mem_support_cond (Law.pr_fiber_pos (record p S) hy)).mp hz).2

variable [Fintype I]

theorem loss_bound [Nonempty I] :
    ν.ex (loss p ν S) ≤ (S.card:ℝ)*log (Fintype.card I) := by
  let κ := ν.map (record p S)
  have cost := Depth.Selection.H_bound κ
  rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,log_pow] at cost
  have eq : κ.ex (fun a => -log (κ.mass a)) = Depth.Selection.H κ := by
    rw [Law.ex_eq_sum_mass]
    simp only [Depth.Selection.H,negMulLog_def,neg_mul,mul_neg]
  apply le_trans _ cost
  rw [← eq]
  exact (ν.ex_map (record p S) (fun a => -log (κ.mass a))).symm.le

def count (B : ℝ) (F : I → I → ℝ) :=
  ((univ.filter fun i => ∃ j, 1/B^200 < F i j).card:ℝ)

def variation (F : I → I → ℝ) (z y : G) :=
  ∑ i, ∑ j, (F (p z i) j - F (p y i) j)^2

def Bound (A : Finset G) (B : ℝ) : Prop :=
  ∀ F : I → I → ℝ, (∀ i j, 0 ≤ F i j) → (∀ i, ∑ j, F i j = 1) →
    (∀ j, ∑ i, F i j = 1) → ∀ E : Finset G, E ⊆ A → ∀ ne : E.Nonempty, ∀ y ∈ A,
    count B F ≤ log (A.card:ℝ)-log (E.card:ℝ)+(Fintype.card I:ℝ)/B^20+
      B^3000*(unifOn E ne).ex (fun z => variation p F z y)

theorem record_bound {A : Finset G} (ne : A.Nonempty) {B : ℝ} (cols : Bound p A B)
    (μ : Law G) (T : Finset I) (x : G) (y : G) (hy : y ∈ A) :
    count B (prediction p μ T x) ≤
      loss p (unifOn A ne) S y + (Fintype.card I:ℝ)/B^20 +
      B^3000*(redraw p (unifOn A ne) S y).ex (fun z => variation p (prediction p μ T x) z y) := by
  let E := A.filter (fun z => record p S z = record p S y)
  have inside : E ⊆ A := filter_subset _ _
  have nonempty : E.Nonempty := ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  have price : loss p (unifOn A ne) S y = log (A.card:ℝ)-log (E.card:ℝ) := by
    rw [loss,Law.mass_map,pr_unifOn,log_div
      (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr nonempty).ne')
      (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ne).ne'),neg_sub]
  rw [price,redraw,unifOn_cond _ _ _ nonempty]
  exact cols _ (fun _ _ => Law.pr_nonneg _ _) (row p μ T x) (col p μ T x)
    E inside nonempty y hy

variable [DecidableEq I]

theorem triangle (μ : Law G) {y z : G} (same : record p S z = record p S y) (x : G) :
    variation p (prediction p μ (S.image (p y)) x) z y ≤
      2*discrepancy p μ ν S z x + 2*discrepancy p μ ν S y x := by
  have eq := (record_eq p _).mp same
  have image : S.image (p z) = S.image (p y) := image_congr (fun i hi => eq i hi)
  have keys : record p S (x*z) = record p S (x*y) := by
    apply (record_eq p S).mpr
    intro i hi
    rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,eq i hi]
  unfold variation discrepancy
  rw [image,prediction_eq p _ S keys]
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
  have real (a b c : ℝ) : (a-b)^2 ≤ 2*(a-c)^2+2*(b-c)^2 := by
    nlinarith only [sq_nonneg (a+b-2*c)]
  exact real _ _ _

end Spread

end BabaiDiameter.LogLog.Packing
