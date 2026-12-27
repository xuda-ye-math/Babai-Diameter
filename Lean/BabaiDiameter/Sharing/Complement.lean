import BabaiDiameter.Sharing.Index
import BabaiDiameter.Sections.Singleton

/-! A transitive factor forces the remaining detected factors to act freely modulo the core. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}

def rest (δ : G →* (∀ i, T i)) (i : ι) := ((Pi.evalMonoidHom T i).comp δ).ker

theorem commutes (inside : δ.ker ≤ A) (gen : A ⊔ (factor T i).comap δ = ⊤)
    {x : G} (hx : x ∈ A) (h : x ∈ rest δ i) : x ∈ A.normalCore := by
  apply Primitive.tested gen hx
  intro d hd
  apply inside
  apply MonoidHom.mem_ker.mpr
  rw [map_commutatorElement]
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  funext j
  by_cases e : j = i
  · subst j
    have a : δ x i = 1 := MonoidHom.mem_ker.mp h
    simp [a]
  have b := mem_block.mp (show δ d ∈ factor T i from hd) j (by simpa using e)
  simp [b]

theorem relative [Finite G] (A D : Subgroup G) : (A.subgroupOf D).index ≤ A.index := by
  have p : A.relIndex ⊤ ≠ 0 := by rw [relIndex_top_right]; exact Subgroup.index_pos.ne'
  exact (Subgroup.relIndex_le_of_le_right (show D ≤ ⊤ from le_top) p).trans_eq A.relIndex_top_right
variable [Finite G] [∀ i, Finite (T i)]
variable [Finite ι] [∀ i, IsSimpleGroup (T i)]
  [δ.range.Normal] (na : ∀ i, ¬ IsMulCommutative (T i))
include na

theorem complement (inside : δ.ker ≤ A) (gen : A ⊔ (factor T i).comap δ = ⊤) :
    (((live δ A.normalCore) \ {i}).ncard:ℝ) ≤ 2 * log A.index := by
  let S := live δ A.normalCore \ {i}
  let D := rest δ i
  let p := δ.comp D.subtype
  have := normal_image (δ:=δ) na ((Pi.evalMonoidHom T i).comp δ).ker
  have pn : p.range.Normal := by rw [show p.range = D.map δ from live_id _ _]; exact this
  have sub : S ⊆ support p.range := by
    intro j hj
    obtain ⟨x,hx⟩ := (live_iff.mp hj.1).1
    classical
    obtain ⟨y,hy⟩ := (coordinate (N:=δ.range) (na j) (show δ x ∈ δ.range from ⟨_,rfl⟩) hx (δ x j))
    have dy : y ∈ D := MonoidHom.mem_ker.mpr (show δ y i = 1 by
      rw [hy,Pi.mulSingle_eq_of_ne (Ne.symm (show j ≠ i from hj.2))])
    exact ⟨δ y,⟨⟨y,dy⟩,rfl⟩,by rw [hy,Pi.mulSingle_eq_same]; exact hx⟩
  apply (by_projection (A:=A.subgroupOf D) na sub ?_).trans
  · exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr Subgroup.index_pos)
      (Nat.cast_le.mpr (relative _ _))) (by norm_num)
  · intro x hx j hj
    exact (live_iff.mp hj.1).2 x.val (commutes inside gen hx x.2)

end BabaiDiameter.Sharing
