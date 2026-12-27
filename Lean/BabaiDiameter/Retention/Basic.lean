import BabaiDiameter.Sections.Generation
import BabaiDiameter.Coordinates.Balanced

/-! Retaining a prescribed perfect subgroup inside a normally generated subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Retention
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}

def Hold (V : BallSystem G) (r : ℝ) (P A : Subgroup G) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ P ≤ N ∧ N ≤ A ∧ Controlled V r N

theorem Hold.mono (h : Hold V r P A) (u : r ≤ t) : Hold V t P A := by
  obtain ⟨N,n,p,a,c⟩ := h
  exact ⟨N,n,p,a,c.mono u⟩

theorem Hold.weaken (h : Hold V r P A) (u : A ≤ B) : Hold V r P B := by
  obtain ⟨N,n,p,a,c⟩ := h
  exact ⟨N,n,p,a.trans u,c⟩

theorem Hold.core (h : Hold V r P A) : Hold V r P A.normalCore := by
  obtain ⟨N,n,p,a,c⟩ := h
  exact ⟨N,n,p,normal_le_normalCore.mpr a,c⟩

theorem restrict_perfect (h : P ≤ D) (p : ⁅P,P⁆ = P) :
    ⁅P.subgroupOf D,P.subgroupOf D⁆ = P.subgroupOf D := by
  apply Subgroup.map_injective D.subtype_injective
  rw [Subgroup.map_commutator,map_subgroupOf_eq_of_le h,p]

theorem inside [Fintype D] (c : Controlled V r A) (u : A ≤ D) :
    Controlled (V.restrict D) r (A.subgroupOf D) := by
  obtain ⟨T,rfl,h⟩ := c
  refine ⟨D.subtype ⁻¹' T,?_,fun _ hx => V.mem_restrict.mpr (h hx)⟩
  apply Subgroup.map_injective D.subtype_injective
  rw [MonoidHom.map_closure,map_subgroupOf_eq_of_le u]
  congr 1
  apply Set.image_preimage_eq_of_subset
  exact fun g hg => ⟨⟨g,u (subset_closure hg)⟩,rfl⟩

theorem outside [Fintype D] {J : Subgroup D} (c : Controlled (V.restrict D) r J) :
    Controlled V r (J.map D.subtype) := by
  obtain ⟨T,rfl,h⟩ := c
  refine ⟨D.subtype '' T,(MonoidHom.map_closure D.subtype T).symm,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact V.mem_restrict.mp (h hx)

theorem generated (g : Generating V S s X) : Controlled V s ⊤ :=
  ⟨S,g.gen,Finset.coe_subset.mpr g.short⟩

theorem full (g : Generating V S s X) (e : A = ⊤) : Hold V s P A :=
  ⟨⊤,inferInstance,le_top,e.ge,generated g⟩

variable [Finite G]

theorem restrict_size (D : Subgroup G) (sz : log (Nat.card G) ≤ X) :
    log (Nat.card D) ≤ X := by
  have b := Nat.card_pos (α := D)
  have le : (Nat.card D : ℝ) ≤ Nat.card G := by
    exact_mod_cast Nat.card_le_card_of_injective _ D.subtype_injective
  exact (log_le_log (by positivity) le).trans sz

theorem restrict_gen [Fintype D] (c : Controlled V r D) (rn : 0 ≤ r)
    (sz : log (Nat.card G) ≤ X) :
    Generating (V.restrict D) ((V.restrict D).sets r) r X :=
  { Sections.generate c rn with size := restrict_size D sz }

end BabaiDiameter.Retention
