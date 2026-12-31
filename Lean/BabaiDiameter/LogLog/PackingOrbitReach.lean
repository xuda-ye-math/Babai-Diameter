import BabaiDiameter.LogLog.PackingOrbitCharge
import BabaiDiameter.LogLog.PackingOrbitNetwork

/-! Either a new seed is within three edges of a known seed, or it is
in a component not yet visited. A component pays for its first image. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing.Orbit
open Equiv Subgroup Depth.Normalizer Real Finset
variable {I : Type} [DecidableEq I] {K H : Subgroup (Perm I)}
  {r : ℕ} {D T : Finset I}

def reached (N : Subgroup (Perm I)) (D : Finset I) : Set I :=
  {z | ∃ x ∈ D, z ∈ block N x}

theorem reached_insert (N : Subgroup (Perm I)) (D : Finset I) (t : I) :
    reached N (insert t D) = block N t ∪ reached N D := by
  ext z
  simp [reached]

theorem grow_or_start [Finite I] (trans : Transitive K) (least : Least K r)
    (dom : ∀ z, ∃ x ∈ T, Near K r z x) (dt : D ⊆ T) (ne : D ≠ T) :
    (∃ t ∈ T, t ∉ D ∧ ∃ x ∈ D, ∃ y z : I,
      Near K r x y ∧ Near K r y z ∧ Near K r z t) ∨
    ∃ t ∈ T, t ∉ D ∧ Disjoint (block (network K r) t) (reached (network K r) D) := by
  by_cases h : ∃ t ∈ T, t ∉ D ∧ ∃ x ∈ D, ∃ y z : I,
      Near K r x y ∧ Near K r y z ∧ Near K r z t
  · exact Or.inl h
  let A := {z | ∃ x ∈ D, Near K r x z}
  have closed (y z : I) (hy : y ∈ A) (yz : Near K r y z) : z ∈ A := by
    obtain ⟨x,hx,xy⟩ := hy
    obtain ⟨t,ht,zt⟩ := dom z
    have known : t ∈ D := by
      by_contra out
      exact h ⟨t,ht,out,x,hx,y,z,xy,yz,zt⟩
    exact ⟨t,known,zt.symm trans⟩
  have inv : network K r ≤ keep A := closed_cut fun y z yz =>
    ⟨fun hy => closed y z hy yz,fun hz => closed z y hz (yz.symm trans)⟩
  obtain ⟨t,ht,out⟩ := not_subset.mp (fun sub => ne (le_antisymm dt sub))
  have fresh : t ∉ A := by
    rintro ⟨x,hx,xt⟩
    exact h ⟨t,ht,out,x,hx,x,x,Near.self K least.positive _,Near.self K least.positive _,xt⟩
  refine Or.inr ⟨t,ht,out,Set.disjoint_left.mpr ?_⟩
  rintro z ⟨u,hu,rfl⟩ ⟨x,hx,v,hv,e⟩
  apply fresh
  apply (inv hu t).mp
  rw [← e]
  exact (inv hv x).mpr ⟨x,hx,Near.self K least.positive x⟩

end BabaiDiameter.LogLog.Packing.Orbit
