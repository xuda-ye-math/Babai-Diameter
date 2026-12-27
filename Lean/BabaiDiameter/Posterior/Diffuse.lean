import BabaiDiameter.Conjugacy.Difference

/-! Upper bounds for individual atoms that survive products, mixtures and translations. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset Conjugacy
variable {α β G : Type*} [Group G] {μ : Law α} {ν : Law β} {p q : ℝ}

def Diffuse (μ : Law α) (p : ℝ) := ∀ a, μ.mass a ≤ p

namespace Diffuse

theorem nn (h : Diffuse μ p) : 0 ≤ p := by
  obtain ⟨a,_⟩ := μ.support_nonempty
  exact (μ.mass_nonneg a).trans (h a)

theorem mono (h : Diffuse μ p) (pq : p ≤ q) : Diffuse μ q := fun a => (h a).trans pq

theorem of_support (h : ∀ a ∈ μ.support, μ.mass a ≤ p) : Diffuse μ p := by
  obtain ⟨b,hb⟩ := μ.support_nonempty
  intro a
  by_cases ha : a ∈ μ.support
  · exact h a ha
  rw [Law.mass_eq_zero ha]
  exact (μ.mass_nonneg b).trans (h b hb)

theorem unif {S : Finset α} (s : S.Nonempty) :
    Diffuse (unifOn S s) (1/(S.card:ℝ)) := by
  classical
  apply of_support
  rw [support_unifOn]
  intro a ha
  rw [mass_unifOn,ite_eq_left ha]

theorem prod (h : Diffuse μ p) (k : Diffuse ν q) : Diffuse (μ.prod ν) (p*q) := by
  intro a
  rw [Law.mass_prod]
  exact mul_le_mul (h _) (k _) (ν.mass_nonneg _) h.nn

theorem bind {f : α → Law β} (h : ∀ a ∈ μ.support, Diffuse (f a) p) :
    Diffuse (μ.bind f) p := by
  intro b
  rw [Law.mass_bind]
  exact μ.ex_le_const_support fun a ha => h a ha b

theorem map (h : Diffuse μ p) {f : α → β} (inj : Function.Injective f) :
    Diffuse (μ.map f) p := by
  apply of_support
  intro b hb
  obtain ⟨a,_,rfl⟩ := Law.mem_support_map.mp hb
  rw [Law.mass_map_of_injective _ inj]
  exact h _

theorem difference {ρ : Law G} (h : Diffuse ρ p) : Diffuse (diffLaw ρ) p := by
  intro g
  rw [diffLaw,Law.mass_map,Law.pr_prod]
  apply ρ.ex_le_const
  intro a
  exact le_trans (ρ.pr_mono (E' := fun b => b = a*g)
    (fun b hb => (inv_mul_eq_iff_eq_mul.mp hb))) (h _)

theorem event (h : Diffuse μ p) {E : α → Prop} {S : Finset α}
    (sub : ∀ a ∈ μ.support, E a → a ∈ S) :
    μ.pr E ≤ S.card*p := by
  classical
  rw [Law.pr_eq_sum_support]
  have inc : μ.support.filter E ⊆ S := fun _ ha => sub _ (mem_filter.mp ha).1 (mem_filter.mp ha).2
  apply le_trans (sum_le_sum (fun i _ => h i))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inc)) h.nn

end Diffuse
end BabaiDiameter
