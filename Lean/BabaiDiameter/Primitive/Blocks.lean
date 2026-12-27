import BabaiDiameter.Primitive.Subgroup

/-! An imprimitive action is determined by its blocks and its actions inside the blocks. -/
set_option autoImplicit false
namespace BabaiDiameter.Primitive
open Subgroup Real Layers
variable {G : Type*} [Group G] {H D : Subgroup G}

variable (D)

noncomputable def onBlock (q : G ⧸ D) (a : D.normalCore) : D :=
  ⟨(Quotient.out q)⁻¹*a.val*Quotient.out q,
    D.normalCore_le (Subgroup.Normal.conj_mem' inferInstance _ a.property _)⟩

theorem core_detect {x y : D.normalCore}
    (same : ∀ q : G ⧸ D, (↑(onBlock D q x) : D ⧸ (H.subgroupOf D).normalCore) =
      ↑(onBlock D q y)) : x.val⁻¹*y.val ∈ H.normalCore := by
  intro g
  let q : G ⧸ D := ↑g⁻¹
  let r := Quotient.out q
  have h : (r : G ⧸ D) = ↑g⁻¹ := QuotientGroup.out_eq' q
  let b : D := ⟨r⁻¹*g⁻¹, QuotientGroup.eq.mp h⟩
  have k := (QuotientGroup.eq.mp (same q)) b⁻¹
  change (r⁻¹*g⁻¹)⁻¹*((r⁻¹*x.val*r)⁻¹*(r⁻¹*y.val*r))*((r⁻¹*g⁻¹)⁻¹)⁻¹ ∈ H at k
  group at k
  convert k using 1
  group

theorem kernel_index [Finite G] (H : Subgroup G) :
    H.normalCore.relIndex D.normalCore ≤ (H.subgroupOf D).normalCore.index ^ D.index := by
  let N := H.normalCore.subgroupOf D.normalCore
  let K := (H.subgroupOf D).normalCore
  let record : (D.normalCore ⧸ N) → (G ⧸ D) → (D ⧸ K) :=
    fun x q => ↑(onBlock D q (Quotient.out x))
  change N.index ≤ K.index ^ D.index
  rw [index_eq_card,index_eq_card,index_eq_card,← Nat.card_fun]
  apply Nat.card_le_card_of_injective record
  intro x y e
  have a : (Quotient.out x)⁻¹ * Quotient.out y ∈ N :=
    core_detect D (H:=H) (x:=Quotient.out x) (y:=Quotient.out y) (fun q => congrFun e q)
  exact (QuotientGroup.out_eq' x).symm.trans
    ((QuotientGroup.eq.mpr a).trans (QuotientGroup.out_eq' y))

end BabaiDiameter.Primitive
