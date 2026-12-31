import BabaiDiameter.Posterior.Diffuse
import BabaiDiameter.Conjugacy.Fibers
import BabaiDiameter.Walk.Convolution

/-! Uniform comparison of diffuse laws and conjugacy fibers. -/
set_option autoImplicit false
namespace BabaiDiameter
open Conjugacy Finset
variable {G α : Type*} [Group G] {μ : Law α} {ρ : Law G}
  {S : Finset α} {B : Finset G} {p c : ℝ} {x : G}

theorem Conjugacy.Central.probability (h : Central B x c)
    (sub : ρ.support ⊆ B) (atom : Diffuse ρ p) (E : G → Prop)
    (fiber : ∀ u, E u → ∀ v, E v → u⁻¹*x*u = v⁻¹*x*v) : ρ.pr E ≤ c*p := by
  classical
  let T := ρ.support.filter E
  have cnt := h.card ((filter_subset E _).trans sub)
    (fun a ha b hb => fiber a (mem_filter.mp ha).2 b (mem_filter.mp hb).2)
  exact (atom.event (S := T) (fun _ ha he => mem_filter.mpr ⟨ha,he⟩)).trans
    (mul_le_mul_of_nonneg_right cnt atom.nn)

theorem Conjugacy.Central.translated (h : Central B x c)
    (sub : ρ.support ⊆ B) (atom : Diffuse ρ p) (u : G) :
    Diffuse (ρ.map fun g => u*(g⁻¹*x*g)) (c*p) := by
  intro y
  rw [Law.mass_map]
  apply h.probability sub atom
  exact fun _ ha _ hb => mul_left_cancel (ha.trans hb.symm)

end BabaiDiameter
