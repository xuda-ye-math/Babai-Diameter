import BabaiDiameter.LogLog.PackingPrediction

/-! A list bound from point prediction, with reconstruction on each observation fiber. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Hit
open scoped Classical

variable {G I : Type} [Group G] {β : ℝ} {p : G →* Equiv.Perm I} {μ : Law G}

def Bad (p : G →* Equiv.Perm I) (μ : Law G) (β : ℝ) (S : Finset I) (q : I) (g : G) :=
  ∃ j, β < prediction p μ S g q j

private theorem cond_average {X Y : Type} (ρ : Law X) (f : X → Y) (E : X → Prop) :
    ρ.pr E = ρ.ex (fun x => (ρ.cond (fun y => f y = f x)).pr E) := by
  have h := ρ.ex_ex_cond f (fun _ x => if E x then (1:ℝ) else 0)
  rw [Law.ex_map] at h
  simp only [Law.pr_eq]
  exact h.symm

variable {S : Finset I} {q : I} {E : G → Prop} {target : G → I}

private theorem atom (bp : 0 ≤ β) (j : I)
    (recover : ∀ g h, E g → E h → (∀ a ∈ S, p g a = p h a) → target g = target h →
      p g q = p h q) :
    μ.pr (fun g => ¬ Bad p μ β S q g ∧ E g ∧ target g = j) ≤ β := by
  let f : G → (S → I) := fun x a => p x a.val
  let C (x : G) := ¬ Bad p μ β S q x ∧ E x ∧ target x = j
  rw [cond_average _ f]
  apply Law.ex_le_const_support
  intro x hx
  let ρ := μ.cond (fun y => f y = f x)
  have obs : ∀ g ∈ ρ.support, f g = f x :=
    fun _ h => ((Law.mem_support_cond (Law.pr_fiber_pos f hx)).mp h).2
  change ρ.pr C ≤ β
  by_cases h : 0 < ρ.pr C
  · obtain ⟨g,hg,good,hE,hj⟩ := Law.pr_pos_iff.mp h
    have agree : (fun y => f y = f x) = (fun y => ∀ a ∈ S, p y a = p g a) := by
      rw [← obs g hg]
      ext y
      exact ⟨fun h a ha => congrFun h ⟨a,ha⟩,fun h => funext fun a => h _ a.property⟩
    have pred : ρ.pr (fun y => p y q = p g q) ≤ β := by
      unfold ρ
      rw [agree]
      exact le_of_not_gt (fun h => good ⟨p g q,h⟩)
    refine le_trans (ρ.pr_mono_support ?_) pred
    intro y hy cy
    refine recover y g cy.2.1 hE ?_ (cy.2.2.trans hj.symm)
    exact fun a ha => congrFun ((obs y hy).trans (obs g hg).symm) ⟨a,ha⟩
  · exact (not_lt.mp h).trans bp

theorem list_bound (bp : 0 ≤ β) (A : Finset I)
    (recover : ∀ g h, E g → E h → (∀ a ∈ S, p g a = p h a) → target g = target h →
      p g q = p h q) :
    μ.pr (fun g => ¬ Bad p μ β S q g ∧ E g ∧ target g ∈ A) ≤ A.card * β := by
  let F (j : I) (g : G) := ¬ Bad p μ β S q g ∧ E g ∧ target g = j
  refine (Law.pr_mono μ ?_).trans (Law.pr_exists_mem_le_card_mul μ A (E := F)
    (fun j _ => atom bp j recover))
  exact fun g h => ⟨target g,h.2.2,h.1,h.2.1,rfl⟩

theorem direct (bp : 0 ≤ β) (A : Finset I) :
    μ.pr (fun g => p g q ∈ A) ≤ μ.pr (Bad p μ β S q) + A.card * β := by
  have h := list_bound (μ := μ) (p := p) (S := S) (q := q)
    (E := fun _ => True) (target := fun g => p g q) bp A (fun _ _ _ _ _ e => e)
  refine (μ.pr_le_add ?_).trans (add_le_add le_rfl h)
  intro x hx
  exact or_iff_not_imp_left.mpr (fun good => ⟨good,trivial,hx⟩)

end BabaiDiameter.LogLog.Packing.Hit
