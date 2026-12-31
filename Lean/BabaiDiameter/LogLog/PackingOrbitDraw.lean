import Shared.Probability.Bernoulli

/-! Sample coordinates independently. When a witness avoids the coordinates
already used, resampling it preserves all the previous tests. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Orbit
open Finset Real
variable {I : Type} [Fintype I] [DecidableEq I]

def draw (I : Type) [Fintype I] (p : ℝ) : Law (I → Bool) := Law.pi fun _ => coin p

def chosen (x : I → Bool) := univ.filter fun i => x i = true

def Miss (P : Finset I → Prop) (U : Finset I) (x : I → Bool) :=
  ∀ A : Finset I, Disjoint U A → P A → ¬ A ⊆ chosen x

variable {p : ℝ} {P : Finset I → Prop} {A U : Finset I}

omit [DecidableEq I] in
theorem hit (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : Finset I) :
    (draw I p).pr (fun x => A ⊆ chosen x) = p^A.card := by
  have h := Law.pr_pi_forall_mem (fun _ : I => coin p) A (fun _ b => b = true)
  apply Eq.trans _ (h.trans (by simp [pr_coin h0 h1]))
  apply Law.pr_congr
  intro x
  simp only [Finset.subset_iff,chosen,mem_filter,mem_univ,true_and]

theorem miss_step (h0 : 0 ≤ p) (h1 : p ≤ 1) (good : P A) (d : Disjoint U A) :
    (draw I p).pr (Miss P U) ≤ (draw I p).pr (Miss P (U ∪ A)) * (1-p^A.card) := by
  let μ := draw I p
  let mix (w : (I → Bool) × (I → Bool)) (i : I) := if i ∈ A then w.2 i else w.1 i
  have law : (μ.prod μ).map mix = μ := Law.pi_resample (fun _ : I => coin p) (· ∈ A)
  have cmp (w : (I → Bool) × (I → Bool)) (h : Miss P U (mix w)) :
      Miss P (U ∪ A) w.1 ∧ ¬A ⊆ chosen w.2 := by
    constructor
    · intro B dis witness all
      obtain ⟨du,da⟩ := disjoint_union_left.mp dis
      apply h B du witness
      intro i hi
      have out := disjoint_left.mp da.symm hi
      simpa [chosen,mix,out] using all hi
    · intro all
      apply h A d good
      intro i hi
      simpa [chosen,mix,hi] using all hi
  calc
    _ = ((μ.prod μ).map mix).pr (Miss P U) := congrArg (fun ν => Law.pr ν (Miss P U)) law.symm
    _ ≤ (μ.prod μ).pr (fun w => Miss P (U ∪ A) w.1 ∧ ¬A ⊆ chosen w.2) :=
      (μ.prod μ).pr_mono cmp
    _ = _ := by
      rw [Law.pr_prod_and μ μ (Miss P (U ∪ A)) (fun x => ¬A ⊆ chosen x),Law.pr_not]
      rw [show μ.pr (fun x => A ⊆ chosen x) = p^A.card from hit h0 h1 A]

def Plenty (P : Finset I → Prop) (r : ℕ) :=
  ∀ U : Finset I, 3*U.card < r →
    ∃ A : Finset I, Disjoint U A ∧ A.card ≤ 4 ∧ P A

theorem miss_bound {r : ℕ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : Plenty P r)
    (m : ℕ) (size : 3*U.card + 12*m ≤ r) :
    (draw I p).pr (Miss P U) ≤ (1-p^4)^m := by
  induction m generalizing U with
  | zero => rw [pow_zero]; exact Law.pr_le_one _ _
  | succ m ih =>
    obtain ⟨A,d,small,good⟩ := h U (by omega)
    have step := ih (U := U ∪ A) (by have := card_union_le U A; omega)
    apply le_trans (miss_step h0 h1 good d)
    rw [pow_succ]
    exact mul_le_mul step (sub_le_sub_left (pow_le_pow_of_le_one h0 h1 small) _)
      (sub_nonneg.mpr (pow_le_one₀ h0 h1)) (pow_nonneg
        (sub_nonneg.mpr (pow_le_one₀ h0 h1)) _)

end BabaiDiameter.LogLog.Packing.Orbit
