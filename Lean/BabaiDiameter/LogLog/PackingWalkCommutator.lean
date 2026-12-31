import BabaiDiameter.LogLog.PackingWalkUniform

/-! A commutator with a fresh conjugate moves many points with constant probability. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

theorem ex_pr_swap {A C : Type} (μ : Law A) (ν : Law C) (E : A → C → Prop) :
    μ.ex (fun a => ν.pr (E a)) = ν.ex (fun c => μ.pr fun a => E a c) :=
  μ.ex_comm ν (fun a c => if E a c then 1 else 0)

theorem often {A : Type} (μ : Law A) {f : A → ℝ} {c : ℝ}
    (lo : ∀ a, 0 ≤ f a) (cp : 0 < c) (avg : μ.ex f ≤ c/2) :
    1/2 ≤ μ.pr (fun a => f a ≤ c) := by
  have h := μ.pr_gt_le lo cp
  have e : μ.pr (fun a => ¬ f a ≤ c) ≤ 1/2 := by
    simp only [not_le]
    exact h.trans ((div_le_iff₀ cp).mpr (by linarith only [avg]))
  rw [Law.pr_not] at e
  linarith only [e]

variable {G Y : Type} [Group G] [Finite G] [Fintype Y] [Nonempty Y] [MulAction G Y]

private theorem uniform_agree (r : Rich G Y) (s : G) {a b : Y} (ne : b ≠ a) :
    (unif G).pr (fun g => twist s g • b = s • twist s g • a) ≤
      fixedRatio Y s + 1/100 + 1/100 := by
  let F := fun (c : Y) (g : G) => twist s g • a = c
  let R := fun (c : Y) (g : G) =>
    s • c ∉ ({a,b,c} : Finset Y) ∧ twist s g • b = s • c ∧ F c g
  let ν := unif G
  have single (c : Y) : ν.pr (R c) ≤ ν.pr (F c)/100 := by
    by_cases hd : s • c ∈ ({a,b,c} : Finset Y)
    · rw [ν.pr_eq_zero (fun _ h => h.1 hd)]
      exact div_nonneg (ν.pr_nonneg _) (by norm_num)
    have small : ({a,b,c} : Finset Y).card ≤ 3 := by
      have h1 := card_insert_le a ({b,c} : Finset Y)
      have h2 := card_insert_le b ({c} : Finset Y)
      rw [card_singleton] at h2
      omega
    refine (ν.pr_mono (fun _ h => h.2)).trans
      (r.fiber s small (by simp) hd (F c) ?_)
    intro x hx g
    have ha := hx a (by simp)
    have hc := hx c (by simp)
    unfold F
    rw [twist_left s x g ha]
    exact ⟨fun h => smul_left_cancel x (h.trans hc.symm),fun h => by rw [h,hc]⟩
  have all : ν.pr (fun g => ∃ c, R c g) ≤ 1/100 := by
    apply (ν.pr_exists_le R).trans
    apply (sum_le_sum (s := univ) (fun c _ => single c)).trans
    have total : (∑ c, ν.pr (F c)) = 1 := by
      have h := ν.pr_eq_sum_fiber (fun _ => True) (fun g => twist s g • a)
      simpa only [Law.pr_true,and_true] using h.symm
    rw [← Finset.sum_div,total]
  let A := fun g => twist s g • b = b ∨ twist s g • b = a
  have common : ν.pr A ≤ fixedRatio Y s + 1/100 :=
    (ν.pr_or_le _ _).trans (add_le_add (r.fixed s b).le (r.other s ne.symm))
  apply le_trans _ (add_le_add common all)
  apply Law.pr_le_add
  intro g eq
  by_cases h : A g
  · exact .inl h
  right
  refine ⟨twist s g • a,?_,eq,rfl⟩
  rw [← eq]
  simp only [mem_insert,mem_singleton]
  rintro (h1 | h2 | h3)
  · exact h (.inr h1)
  · exact h (.inl h2)
  · exact ne (smul_left_cancel _ h3)

omit [Finite G] in
private theorem fixed_comm (s v : G) :
    fixedRatio Y ⁅s,v⁆ = (unif Y).pr (fun a => v • s • a = s • v • a) := by
  rw [fixedRatio,← pr_unif_equiv (MulAction.toPerm (v*s))]
  apply Law.pr_congr
  intro a
  change ⁅s,v⁆ • ((v*s) • a) = (v*s) • a ↔ _
  have eq : ⁅s,v⁆*(v*s) = s*v := by rw [commutatorElement_def]; group
  rw [← mul_smul,eq,mul_smul,mul_smul,eq_comm]

theorem Mixing.commutator {B : ℝ} {μ : Law G} (mix : Mixing B μ)
    (bp : 1000 ≤ B) (size : (Fintype.card Y:ℝ) ≤ B^3) (r : Rich G Y)
    {s : G} (good : fixedRatio Y s ≤ 1/10) :
    1/2 ≤ μ.pr (fun g => fixedRatio Y ⁅s,twist s g⁆ ≤ 1/2) := by
  apply often μ (f := fun g => fixedRatio Y ⁅s,twist s g⁆)
    (fun _ => Law.pr_nonneg _ _) (by norm_num)
  simp only [fixed_comm]
  rw [ex_pr_swap]
  refine ((unif Y).ex_le_add_pr (bad := fun a => s • a = a) (c := 13/100)
    (by norm_num) (fun _ => Law.pr_le_one _ _) ?_).trans ?_
  · intro a ha
    apply (mix.conjugate_pair bp size s a (s • a) (fun y z => z = s • y)).trans
    linarith only [uniform_agree r s ha,good]
  · unfold fixedRatio at good
    linarith only [good]

end BabaiDiameter.LogLog.Packing
