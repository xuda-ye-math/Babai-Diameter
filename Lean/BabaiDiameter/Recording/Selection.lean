import BabaiDiameter.Recording.Entropy

/-! Choosing a single random tape by averaging over every possible input. -/
set_option autoImplicit false
namespace BabaiDiameter.Recording
open Finset Vtlean.NonVN Real
variable {A E B : Type*} [Fintype A] [Fintype E] [Fintype B] [Nonempty A]

variable {Ω : Type*} (μ : Law Ω) (m : Ω → (E → A) → E → Prop)

theorem select (rare : ∀ x i, μ.pr (fun g => m g x i) ≤ 1/1000) :
    ∃ g ∈ μ.support, (unif (E → A)).ex (count (m g)) ≤ Fintype.card E / 1000 := by
  classical
  obtain ⟨g,hg,low⟩ := μ.exists_mem_le_ex (fun g => (unif (E → A)).ex (count (m g)))
  refine ⟨g,hg,low.trans ?_⟩
  rw [μ.ex_comm (unif (E → A)) (fun g x => count (m g) x)]
  apply Law.ex_le_const
  intro x
  have h := sum_le_sum (s:=univ) (fun i _ => rare x i)
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  have eq : μ.ex (fun g => count (m g) x) = ∑ i, μ.pr (fun g => m g x i) :=
    μ.ex_card_filter univ (fun i g => m g x i)
  rw [eq]
  exact h.trans_eq (by ring)


end BabaiDiameter.Recording
