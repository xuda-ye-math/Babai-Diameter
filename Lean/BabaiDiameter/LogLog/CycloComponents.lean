import BabaiDiameter.LogLog.CycloJointImage

/-! Group the joint spaces by the value of the selected word. The grouped
components satisfy the two different requirements of the peak estimate. -/
set_option autoImplicit false
noncomputable section

open Polynomial

namespace BabaiDiameter.LogLog.Cyclo.Joint
open Module.End

variable {E G : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  {U : G →* Module.End ℂ E} {μ : G → ℂ} {h : ℕ}
  {D Z n : ℕ} {S : Set G}
  {ν : G → ℂ} {m k : ℕ}
  {b : G} {x : E} {P : ℤ[X]} {c : ℕ}

def component (T : Module.End ℂ E) (P : ℤ[X]) (D n h : ℕ) (z : ℂ) : Submodule ℂ E :=
  LinearMap.ker ((T - z • 1)^D) ⊓
    if orderOf z = n then LinearMap.ker ((T - z • 1)^h) else LinearMap.ker (aeval T P)

theorem Data.component_le (d : Data U S D ν m k) (sel : Selection D n h c P)
    (cost : m*k ≤ n*h) (b : G) :
    space U ν ≤ component (U b) P D n h (ν b) := by
  intro y hy
  have zero := d.dep.pow_zero b y hy
  refine ⟨power_zero _ zero d.hd,?_⟩
  split
  · rename_i e
    exact power_zero _ zero (d.depth_bound cost e).1
  · exact d.killed sel cost ‹_› hy

theorem Covers.components [FiniteDimensional ℂ E] (covers : Covers U S D n h)
    (comm : ∀ g k, Commute (U g) (U k)) (sel : Selection D n h c P)
    {A : Finset ℂ} (spec : ∀ z, (U b).HasEigenvalue z ↔ z ∈ A) (x : E) :
    ∃ u : ℂ → E, x = ∑ z ∈ A, u z ∧ (∀ z ∈ A, ((U b - z • 1)^D) (u z) = 0) ∧
      (∀ z ∈ A, orderOf z = n → ((U b - z • 1)^h) (u z) = 0) ∧
      (∀ z ∈ A, orderOf z ≠ n → (aeval (U b) P) (u z) = 0) := by
  let W := component (U b) P D n h
  have all : ⊤ ≤ ⨆ z ∈ A, W z := by
    rw [← span_spaces comm]
    apply iSup_le
    intro ν
    by_cases empty : space U ν = ⊥
    · rw [empty]; exact bot_le
    obtain ⟨m,k,d,cost⟩ := covers ν empty
    have mem := (spec _).mp (has_eigen d.dep b)
    exact (d.component_le sel cost b).trans
      (le_iSup₂ (f:=fun z (_ : z ∈ A) => W z) (ν b) mem)
  obtain ⟨u,e⟩ := (Submodule.mem_iSup_finset_iff_exists_sum W x).mp (all Submodule.mem_top)
  refine ⟨fun z => u z,e.symm,fun z _ => (u z).property.1,?_,?_⟩
  · intro z _ eq
    have v := (u z).property.2
    rw [ite_eq_left eq] at v
    exact v
  · intro z _ ne
    have v := (u z).property.2
    rw [ite_eq_right ne] at v
    exact v

end BabaiDiameter.LogLog.Cyclo.Joint
