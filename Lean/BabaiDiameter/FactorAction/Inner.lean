import BabaiDiameter.FactorAction.Isomorphism
import BabaiDiameter.FactorAction.Permutation

/-! The normal subgroup acting by inner automorphisms and its coordinate conditions. -/
set_option autoImplicit false
namespace BabaiDiameter.FactorAction
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}
variable {T : ι → Type*} [∀ i, Group (T i)] {i j k : ι}
  {q : G →* MulAut (∀ i, T i)} {u v : ∀ i, T i} {f g : MulAut (∀ i, T i)}

abbrev inn (H : Type*) [Group H] := (MulAut.conj (G := H)).range

theorem conj_natural (f : MulAut H) (x : H) :
    MulAut.conj (f x) = f * MulAut.conj x * f⁻¹ := by
  apply MulEquiv.ext
  intro y
  rw [MulAut.mul_apply,MulAut.mul_apply,MulAut.conj_apply,MulAut.conj_apply,
    map_mul,map_mul,map_inv,MulAut.apply_inv_self]

instance inn_normal : (inn H).Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ f
  exact ⟨_,conj_natural f x⟩

abbrev inner (δ : G →* MulAut H) := (inn H).comap δ

theorem kernel_le (δ : G →* MulAut H) : δ.ker ≤ inner δ := by
  intro x hx
  apply Subgroup.mem_comap.mpr
  rw [MonoidHom.mem_ker.mp hx]
  exact (inn H).one_mem

theorem index_inner [Finite H] (δ : G →* MulAut H) : (inner δ).index ≤ (inn H).index := by
  rw [inner,index_comap]
  exact Nat.le_of_dvd index_pos (relIndex_dvd_index_of_normal _ _)

def atCoord (q : G →* MulAut (∀ i, T i)) (i : ι) : Subgroup G where
  carrier := {x | ∃ y, Coordinates.Inner q (Pi.evalMonoidHom T i) x y}
  one_mem' := ⟨_,Coordinates.identity _ _⟩
  mul_mem' := by
    rintro _ _ ⟨x,a⟩ ⟨y,b⟩
    exact ⟨_,a.mul b⟩
  inv_mem' := by
    rintro _ ⟨x,a⟩
    exact ⟨_,a.inv⟩

theorem inner_eq (q : G →* MulAut (∀ i, T i)) : inner q = ⨅ i, atCoord q i := by
  apply le_antisymm
  · refine le_iInf fun i x h => ?_
    obtain ⟨z,e⟩ := Subgroup.mem_comap.mp h
    exact ⟨z i,(Coordinates.inner_id.mpr e.symm).project (Pi.evalMonoidHom T i)⟩
  intro x hx
  have l : ∀ i, ∃ y, Coordinates.Inner q (Pi.evalMonoidHom T i) x y :=
    fun i => iInf_le (atCoord q) i hx
  choose y h using l
  exact ⟨y,MulEquiv.ext fun z => funext fun i => (h i z).symm⟩

theorem coord_eq (h : ∀ x, Route (q x) i i) : atCoord q i = inner (action q h) := by
  classical
  ext x
  constructor
  · rintro ⟨z,m⟩
    refine ⟨z,MulEquiv.ext ?_⟩
    intro y
    obtain ⟨v,rfl⟩ := Coordinates.onto T i y
    change z*v i*z⁻¹ = action q h x (v i)
    rw [action_apply]
    exact (m v).symm
  · intro e
    obtain ⟨z,m⟩ := Subgroup.mem_comap.mp e
    refine ⟨z,fun v => ?_⟩
    change q x v i = z*v i*z⁻¹
    rw [← action_apply h,← m,MulAut.conj_apply]

end BabaiDiameter.FactorAction
