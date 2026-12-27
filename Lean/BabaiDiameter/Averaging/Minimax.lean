import BabaiDiameter.Averaging.Support
import BabaiDiameter.Energy.Minimax

/-! A common finite mixture of responses to every point of the first support. -/
set_option autoImplicit false
namespace BabaiDiameter.Averaging
open Real Finset
variable {α β : Type*} [Fintype α] [Fintype β]

theorem common {A : Finset α} {B : Finset β} (a : A.Nonempty)
    (F : β → α → ℝ) {c : ℝ}
    (response : ∀ σ : Law α, σ.support ⊆ A → ∃ b ∈ B, c ≤ σ.ex (F b)) :
    ∃ ρ : Law β, ρ.support ⊆ B ∧ ∀ x ∈ A, c ≤ ρ.ex (fun b => F b x) := by
  let x := a.choose
  have hx : x ∈ A := a.choose_spec
  obtain ⟨y,hy,_⟩ := response (Law.pure x) (pure_sub hx)
  have b : B.Nonempty := ⟨y,hy⟩
  let f := fun (z : α → ℝ) (i : β) => ∑ j, z j * F i j
  have cont (i : β) : Continuous (fun z => f z i) := by unfold f; fun_prop
  have cv (i : β) : ConvexOn ℝ (simplex a) (fun z => f z i) := by
    refine ⟨simplex_convex a,?_⟩
    intro p _ q _ u v _ _ _
    simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,mul_sum,le_refl]
  obtain ⟨⟨z,hz,eq⟩,_,ρ,_,d,_,bd⟩ := capped_minimax (unifOn B b) (log_nn b)
    (le_refl 0) (simplex_ne a) (simplex_convex a) (simplex_compact a) cont cont cv cv
  obtain ⟨σ,hσ,rfl⟩ := simplex_of a hz
  obtain ⟨i,hi,ge⟩ := response σ hσ
  have upper := le_cappedMax (log_nn b) ((supported_iff b).mpr (pure_sub hi)) (f σ.mass)
  rw [Law.ex_pure] at upper
  rw [Law.ex_eq_sum_mass] at ge
  refine ⟨ρ,(supported_iff b).mp d,?_⟩
  intro j hj
  have low := bd _ (pure_simplex a hj)
  rw [← eq,pairMax,zero_mul,add_zero,zero_mul,add_zero] at low
  apply (ge.trans (upper.trans low)).trans_eq
  apply ρ.ex_congr
  intro i
  exact (Law.ex_eq_sum_mass (Law.pure j) (F i)).symm.trans (Law.ex_pure _ _)

end BabaiDiameter.Averaging
