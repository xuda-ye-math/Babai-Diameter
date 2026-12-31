import BabaiDiameter.LogLog.PackingHitExceptional
import BabaiDiameter.LogLog.PackingHitPosterior

/-! A list estimate for an output that determines the missing point on each hit. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Hit
open scoped Classical

variable {G X I : Type} [Group G] [Fintype I] [DecidableEq I] {α β θ : ℝ}
  (p : G →* Equiv.Perm I) (μ : Law G)

def exception (β θ : ℝ) (q : I) :=
  ((trials I θ).map union).ex (fun S => μ.pr (Bad p μ β S q))

theorem exception_sum (β θ : ℝ) :
    ∑ q, exception p μ β θ q = ((trials I θ).map union).ex (fun S =>
      μ.ex (fun x => ((Finset.univ.filter fun i => ∃ j, β < prediction p μ S x i j).card:ℝ))) := by
  unfold exception
  rw [← Law.ex_sum _ _ (fun q S => μ.pr (Bad p μ β S q))]
  apply Law.ex_congr
  intro S
  exact (μ.ex_card_filter Finset.univ (fun q x => ∃ j, β < prediction p μ S x q j)).symm

theorem output (pos : 0 < θ) (le : θ ≤ 1) (bp : 0 ≤ β) (q : I)
    (ρ : Law X) (F : G → X → Prop) (t : G → X → Triple I) (target : G → X → I)
    (sp : ∀ g, sparse ρ (F g) (t g) α)
    (recover : ∀ S : Sets I, ∀ x g h, accept S (t g x) → accept S (t h x) →
      (∀ a ∈ union S, p g a = p h a) → target g x = target h x → p g q = p h q)
    (A : Finset I) :
    (μ.prod ρ).pr (fun u => target u.1 u.2 ∈ A) ≤
      μ.ex (fun g => ρ.pr (fun x => ¬ F g x)) + 2 * exception p μ β θ q +
        (A.card*β + 3*α/θ^3) / θ^3 := by
  let σ := trials I θ
  let D (g : G) (S : Sets I) := Bad p μ β (union S) q g
  let M (g : G) (S : Sets I) (x : X) :=
    ¬ D g S ∧ accept S (t g x) ∧ target g x ∈ A
  have good : μ.ex (fun g => σ.ex (fun S => ρ.pr (M g S))) ≤ A.card*β := by
    rw [Law.ex_comm μ σ (fun g S => ρ.pr (M g S))]
    apply Law.ex_le_const
    intro S
    rw [swap _ ρ (fun g => M g S)]
    apply Law.ex_le_const
    intro x
    exact list_bound (S := union S) (q := q) (p := p) (μ := μ)
      (E := fun g => accept S (t g x)) (target := fun g => target g x) bp A (recover S x)
  have bad : μ.ex (fun g => σ.pr (D g)) = exception p μ β θ q := by
    unfold exception
    rw [Law.ex_map,swap _ _ D]
  have main (g : G) : θ^3 * ρ.pr (fun x => target g x ∈ A) ≤
      θ^3 * ρ.pr (fun x => ¬ F g x) + σ.ex (fun S => ρ.pr (M g S)) +
      2*θ^3 * σ.pr (D g) + 3*α/θ^3 :=
    light_hits pos le (sp g) (D g) (fun x => target g x ∈ A)
  have h := μ.ex_mono main
  rw [Law.ex_const_mul,Law.ex_add,Law.ex_add,Law.ex_add,Law.ex_const_mul,
    Law.ex_const_mul,bad,Law.ex_const] at h
  have dp := pow_pos pos 3
  apply le_of_mul_le_mul_left _ dp
  rw [Law.pr_prod,mul_add,mul_div_cancel₀ _ dp.ne']
  linarith only [h,good]

end BabaiDiameter.LogLog.Packing.Hit
