import BabaiDiameter.LogLog.PackingHitPath
import BabaiDiameter.LogLog.PackingHitVariance

/-! Fiber bounds for each light trajectory and the total weight of discarded paths. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Hit
open scoped Classical

variable {G I : Type} [Group G] (p : G →* Equiv.Perm I) (ν : Law G) {α : ℝ}

theorem light_sparse (ap : 0 ≤ α) (q : I) (g : G) :
    sparse (ν.prod ν) (light p ν α q g) (path p q g) α := by
  refine ⟨?_,?_,?_⟩
  · intro i
    let E (b : G) := ¬ InvHot p ν α (p g q) b ∧ (p b)⁻¹ (p g q) = p g i
    calc
      _ ≤ (ν.prod ν).pr (fun u => E u.1) := by
        refine Law.pr_mono _ ?_
        intro u h
        exact ⟨h.1.1,(inv_move_apply p g u.1 q).symm.trans (congrArg (p g) h.2)⟩
      _ = ν.pr E := by rw [Law.pr_prod]; simp only [Law.pr_eq,Law.ex_const]
      _ ≤ α := not_hot ν (fun b => (p b)⁻¹ (p g q)) ap (p g i)
  · intro i
    rw [Law.pr_prod]
    apply Law.ex_le_const
    intro b
    refine le_trans (ν.pr_mono ?_) (not_hot ν (fun s => (p s)⁻¹ ((move p g b)⁻¹ q)) ap i)
    intro s h
    exact ⟨h.1.2,h.2⟩
  · intro i
    rw [Law.pr_prod]
    apply Law.ex_le_const
    intro b
    let a := move p g b
    refine le_trans (ν.pr_mono ?_) (not_hot ν (fun s => (p s)⁻¹ (a⁻¹ q)) ap (a⁻¹ i))
    intro s h
    refine ⟨h.1.2,?_⟩
    exact (Equiv.Perm.inv_eq_iff_eq).mpr h.2.symm |>.symm

variable [Fintype I]

private theorem de_morgan {A B : Prop} : ¬ (¬ A ∧ ¬ B) → A ∨ B := by tauto

theorem discard (B : ℝ) (g : G) :
    ∑ q, (ν.prod ν).pr (fun u => ¬ light p ν (1/B^100) q g u) ≤ 2 * heavy p B ν := by
  let H := InvHot p ν (1/B^100)
  have sum (e : Equiv.Perm I) : ∑ q, ν.pr (H (e q)) = heavy p B ν :=
    (Equiv.sum_comp e (fun q => ν.pr (H q))).trans (inverse p B ν).symm
  let E (q : I) (u : G × G) := H (p g q) u.1
  let F (q : I) (u : G × G) := H ((move p g u.1)⁻¹ q) u.2
  have first (q : I) : (ν.prod ν).pr (E q) = ν.pr (H (p g q)) := by
    rw [Law.pr_prod]
    simp only [E,Law.pr_eq,Law.ex_const]
  have second : ∑ q, (ν.prod ν).pr (F q) = heavy p B ν := by
    simp only [Law.pr_prod,F]
    rw [← Law.ex_sum ν _ (fun q b => ν.pr (H ((move p g b)⁻¹ q)))]
    simp only [sum,Law.ex_const]
  calc
    _ ≤ ∑ q, ((ν.prod ν).pr (E q) + (ν.prod ν).pr (F q)) := by
      apply Finset.sum_le_sum
      intro q _
      apply Law.pr_le_add
      intro u
      change ¬ (¬ E q u ∧ ¬ F q u) → E q u ∨ F q u
      exact de_morgan
    _ = _ := by simp only [Finset.sum_add_distrib,first,sum,second,two_mul]

end BabaiDiameter.LogLog.Packing.Hit
