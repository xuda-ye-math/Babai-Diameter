import BabaiDiameter.Mixing.Letters
import BabaiDiameter.Mixing.Heavy

/-! Lifts of a generating set containing the identity give short moving steps. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

open OrbitSize Finset
variable {G : Type*} [Group G] {p : H →* G} {ρ : H →* (V ≃ₗ[K] V)}

theorem lifted (onto : Function.Surjective p) {A : Set G} (gen : Subgroup.closure A = ⊤)
    (one : 1 ∈ A) : Subgroup.closure (p ⁻¹' A) = ⊤ := by
  let L := Subgroup.closure (p ⁻¹' A)
  have ker : p.ker ≤ L := by
    intro h hh
    apply Subgroup.subset_closure
    change p h ∈ A
    rwa [MonoidHom.mem_ker.mp hh]
  have map : L.map p = ⊤ := by
    apply top_unique
    rw [← gen]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := onto x
    exact ⟨y,Subgroup.subset_closure hx,rfl⟩
  change L = ⊤
  rw [← Subgroup.comap_map_eq_self ker,map,Subgroup.comap_top]

theorem lazy [FiniteDimensional K V] (irr : Irreducible ρ) {S : Set H}
    (gen : Subgroup.closure S = ⊤) (one : 1 ∈ S) :
    ∃ ν : Law H, Moving ρ ν ((finrank K V:ℝ)^2+1) ∧ (ν.support : Set H) ⊆ S := by
  classical
  obtain ⟨A,h1,sub,small,moves⟩ := letters ρ irr gen one
  have ne : A.Nonempty := ⟨1,h1⟩
  have low : (A.card:ℝ) ≤ (finrank K V:ℝ)^2+1 := by exact_mod_cast small
  have heavy (g : H) (hg : g ∈ A) : Heavy (unifOn A ne) ((finrank K V:ℝ)^2+1) g := by
    rw [Heavy,mass_unifOn,ite_eq_left hg,← mul_div_assoc,mul_one]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne))).mpr (by rwa [one_mul])
  refine ⟨unifOn A ne,⟨by positivity,heavy 1 h1,?_⟩,by rwa [support_unifOn]⟩
  intro W nz nt
  obtain ⟨t,ht,out⟩ := moves W nz nt
  exact ⟨t,heavy t ht,out⟩


end BabaiDiameter.Mixing
