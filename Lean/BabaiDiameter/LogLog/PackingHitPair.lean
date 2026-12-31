import BabaiDiameter.LogLog.PackingHitSample

/-! The probability of hitting a pair of trajectories and the first moment. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Hit
open scoped Classical

variable {I X Y : Type} {θ : ℝ}

theorem swap (μ : Law X) (ν : Law Y) (E : X → Y → Prop) :
    μ.ex (fun x => ν.pr (E x)) = ν.ex (fun y => μ.pr (fun x => E x y)) := by
  simp only [Law.pr_eq]
  exact μ.ex_comm ν fun x y => if E x y then (1:ℝ) else 0

variable [Fintype I]

private theorem selected_two (nn : 0 ≤ θ) (le : θ ≤ 1) {x y : I} (ne : x ≠ y) :
    (sample I θ).pr (fun S => x ∈ S ∧ y ∈ S) = θ^2 := by
  simpa only [sample,Law.pr_map,Finset.insert_subset_iff,Finset.singleton_subset_iff,
    Finset.card_pair ne] using Orbit.hit nn le ({x,y} : Finset I)

def conflict (x y : Triple I) : Prop :=
  x.1 = y.1 ∨ x.2.1 = y.2.1 ∨ x.2.2 = y.2.2

theorem joint (nn : 0 ≤ θ) (le : θ ≤ 1) {x y : Triple I} (ok : ¬ conflict x y) :
    (trials I θ).pr (fun S => accept S x ∧ accept S y) = (θ^3)^2 := by
  let m := sample I θ
  let E (i j : I) (s : Finset I) := i ∈ s ∧ j ∈ s
  have good {i j : I} (ne : i ≠ j) : m.pr (E i j) = θ^2 := selected_two nn le ne
  have rel := Law.pr_prod_and m (m.prod m) (E x.1 y.1)
    (fun s => E x.2.1 y.2.1 s.1 ∧ E x.2.2 y.2.2 s.2)
  simp only [conflict,not_or] at ok
  rw [Law.pr_prod_and m m (E x.2.1 y.2.1) (E x.2.2 y.2.2),good ok.1,good ok.2.1,
    good ok.2.2] at rel
  refine (Law.pr_congr _ ?_).trans (rel.trans (by ring))
  intro s
  unfold accept E
  tauto

theorem first_moment (nn : 0 ≤ θ) (le : θ ≤ 1) (ρ : Law X) (F : X → Prop)
    (t : X → Triple I) : (trials I θ).ex (fun S => ρ.pr (fun x => F x ∧ accept S (t x))) =
      θ^3 * ρ.pr F := by
  rw [swap _ ρ (fun S x => F x ∧ accept S (t x)),Law.pr_eq,← Law.ex_const_mul]
  apply Law.ex_congr
  intro x
  by_cases h : F x
  · simp only [h,true_and,accepted nn le,↓reduceIte,mul_one]
  · simp only [h,false_and,Law.pr_false,↓reduceIte,mul_zero]

end BabaiDiameter.LogLog.Packing.Hit
