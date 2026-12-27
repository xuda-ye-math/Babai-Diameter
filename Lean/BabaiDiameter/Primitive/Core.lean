import BabaiDiameter.Length.Small
import BabaiDiameter.Layers.Join

/-! A test for membership in the normal core using a normal supplement. -/
set_option autoImplicit false
namespace BabaiDiameter.Primitive
open Real Subgroup Layers Length
open scoped commutatorElement
variable {G : Type*} [Group G] {H D : Subgroup G}

theorem tested [D.Normal] (gen : H ⊔ D = ⊤) {a : G} (ha : a ∈ H)
    (comm : ∀ d ∈ D, ⁅a,d⁆ ∈ H) : a ∈ H.normalCore := by
  intro g
  have mem : g ∈ H ⊔ D := gen.symm ▸ Subgroup.mem_top _
  obtain ⟨h,hh,d,hd,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp mem
  have k : d*a*d⁻¹ ∈ H := by
    rw [show d*a*d⁻¹ = ⁅a,d⁆⁻¹*a by rw [commutatorElement_def]; group]
    exact H.mul_mem (H.inv_mem (comm _ hd)) ha
  rw [show h*d*a*(h*d)⁻¹ = h*(d*a*d⁻¹)*h⁻¹ by group]
  exact H.mul_mem (H.mul_mem hh k) (H.inv_mem hh)

theorem descent [Group.IsSolvable G] (h : H ≠ ⊤)
    (maximal : ∀ D : Subgroup G, H < D → D = ⊤) :
    ∃ D : Subgroup G, D.Normal ∧ H ⊔ D = ⊤ ∧ ⁅D,D⁆ ≤ H := by
  obtain ⟨l,z⟩ := Group.IsSolvable.solvable (G:=G)
  by_contra no
  apply h
  apply top_unique
  refine backward (l:=l) ((Layers.top _).le.trans (z.le.trans bot_le)) ?_
  intro i _ step
  by_contra out
  apply no
  have lt : H < H ⊔ term ⊤ i := lt_of_le_not_ge le_sup_left (fun k => out (le_sup_right.trans k))
  exact ⟨_,inferInstance,maximal _ lt,step⟩

theorem regular [Finite G] [D.Normal] (gen : H ⊔ D = ⊤) (ab : ⁅D,D⁆ ≤ H) :
    Nat.card (D.map (QuotientGroup.mk' H.normalCore)) ≤ H.index := by
  classical
  let p := QuotientGroup.mk' H.normalCore
  choose d hd eq using fun x : D.map p => Subgroup.mem_map.mp x.property
  rw [index_eq_card]
  apply Nat.card_le_card_of_injective (fun x : D.map p => (d x : G ⧸ H))
  intro x y xy
  have mem : (d x)⁻¹*d y ∈ H := QuotientGroup.eq.mp xy
  have out := tested gen mem fun a ha => ab (commutator_mem_commutator
    (D.mul_mem (D.inv_mem (hd x)) (hd y)) ha)
  exact Subtype.ext ((eq x).symm.trans ((QuotientGroup.eq.mpr out).trans (eq y)))


end BabaiDiameter.Primitive
