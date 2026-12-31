import BabaiDiameter.LogLog.PackingBalanceForm

/-! The normalized kernel has both marginals equal to the original law. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {I X : Type} {p : Law I} {Q : I → I → ℝ} {b : I → ℝ}

structure Balanced (p : Law I) (Q : I → I → ℝ) (b : I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ Q i j
  symm : ∀ i j, Q i j = Q j i
  pos : ∀ i, 0 < b i
  eq : ∀ i, b i * p.ex (fun j => Q i j * b j) = 1

theorem Balanced.pull (h : Balanced p Q b) (ν : Law X) (f : X → I) (marg : ν.map f = p) :
    Balanced ν (fun x y => Q (f x) (f y)) (fun x => b (f x)) := by
  refine ⟨fun _ _ => h.nn _ _,fun _ _ => h.symm _ _,fun _ => h.pos _,?_⟩
  intro x
  have e := h.eq (f x)
  rw [← marg,Law.ex_map] at e
  exact e

def mask (R : I → Prop) (b : I → ℝ) (i : I) := if R i then b i else 0

def spill (p : Law I) (Q : I → I → ℝ) (b : I → ℝ) (R : I → Prop) (i : I) :=
  b i * p.ex (fun j => Q i j * mask (fun y => ¬ R y) b j)

variable (h : Balanced p Q b) (R : I → Prop)
include h

theorem restricted (i : I) : b i * p.ex (fun j => Q i j * mask R b j) ≤ 1 := by
  refine le_trans ?_ (h.eq i).le
  apply mul_le_mul_of_nonneg_left _ (h.pos i).le
  apply Law.ex_mono
  intro j
  apply mul_le_mul_of_nonneg_left _ (h.nn _ _)
  unfold mask
  split
  · exact le_rfl
  · exact (h.pos _).le

theorem masked : form p Q (mask R b) (mask R b) ≤ p.pr R := by
  rw [Law.pr_eq]
  apply Law.ex_mono
  intro i
  by_cases hi : R i
  · rw [show mask R b i = b i by simp [mask,hi],ite_eq_left hi]
    exact restricted h R i
  · simp [mask,hi]

theorem spill_nonneg (i : I) : 0 ≤ spill p Q b R i := by
  apply mul_nonneg (h.pos i).le
  apply Law.ex_nonneg
  intro j
  apply mul_nonneg (h.nn _ _)
  unfold mask
  split
  · exact (h.pos j).le
  · exact le_rfl

theorem spill_sum (i : I) :
    b i * p.ex (fun j => Q i j * mask R b j) + spill p Q b R i = 1 := by
  unfold spill
  rw [← mul_add,← Law.ex_add]
  refine Eq.trans ?_ (h.eq i)
  apply congrArg (b i * ·)
  apply Law.ex_congr
  intro j
  by_cases hr : R j <;> simp [mask,hr]

theorem spill_mean : p.ex (spill p Q b R) = p.pr (fun x => ¬ R x) := by
  change form p Q b (mask _ b) = _
  rw [form_symm p h.symm,Law.pr_eq]
  apply Law.ex_congr
  intro i
  by_cases hi : R i
  · simp [mask,hi]
  · simp [mask,hi,h.eq]

end BabaiDiameter.LogLog.Packing.Balance
