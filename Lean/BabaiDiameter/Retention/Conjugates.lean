import BabaiDiameter.Retention.Basic

/-! Moving short generators to conjugate subgroups under the action of a normal subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Retention
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}

def Stable (D N : Subgroup G) : Prop :=
  ∀ x ∈ N, ∀ z ∈ D, z * x * z⁻¹ ∈ N

theorem stable {J : Subgroup D} [J.Normal] : Stable D (J.map D.subtype) := by
  rintro _ ⟨x,h,rfl⟩ z hz
  exact ⟨_,Subgroup.Normal.conj_mem x h ⟨z,hz⟩,rfl⟩

def shift (w : G) (N : Subgroup G) : Subgroup G :=
  N.map (MulAut.conj w).toMonoidHom

theorem mem_shift {x w : G} : x ∈ shift w N ↔ w⁻¹*x*w ∈ N :=
  mem_map_equiv (f := MulAut.conj w)

theorem shift_control (c : Controlled V r N) {w : G} (m : w ∈ V.sets t)
    (rn : 0 ≤ r) (tn : 0 ≤ t) : Controlled V (2*t+r) (shift w N) := by
  obtain ⟨T,rfl,k⟩ := c
  refine ⟨(MulAut.conj w).toMonoidHom '' T,(MonoidHom.map_closure _ _).symm,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact V.conjugate tn rn m (k hx)

theorem shift_hold [P.Normal] [B.Normal] [Fintype B] (sub : B ≤ D) (i : N ≤ B)
    (p : P ≤ N) (n : Stable D N) (c : Controlled V r N)
    {w : G} (m : w ∈ V.sets t) (rn : 0 ≤ r) (tn : 0 ≤ t) :
    Hold (V.restrict B) (2*t+r) (P.subgroupOf B) ((shift w N).subgroupOf B) := by
  have j : shift w N ≤ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact Subgroup.Normal.conj_mem _ (i hx) w
  have l : P ≤ shift w N := fun x hx =>
    mem_shift.mpr (p (Subgroup.Normal.conj_mem' inferInstance x hx w))
  refine ⟨_,?_,subgroupOf_mono B l,le_rfl,inside (shift_control c m rn tn) j⟩
  apply (normal_subgroupOf_iff j).mpr
  intro x z hx hz
  apply mem_shift.mpr
  have k := n _ (mem_shift.mp hx) _ (sub (Subgroup.Normal.conj_mem' inferInstance z hz w))
  convert k using 1
  group

theorem test_core {f : G ⧸ D → G} (rep : ∀ i, (↑(f i) : G ⧸ D) = i)
    (n : Stable D N) : (⨅ i, shift (f i) N) ≤ N.normalCore := by
  intro x hx z
  let i := (↑(z⁻¹) : G ⧸ D)
  have w := mem_shift.mp (show x ∈ shift (f i) N from iInf_le (fun j => shift (f j) N) i hx)
  have h : (f i)⁻¹ * z⁻¹ ∈ D := QuotientGroup.eq.mp (rep i)
  have k := n _ w _ (D.inv_mem h)
  convert k using 1
  group

end BabaiDiameter.Retention
