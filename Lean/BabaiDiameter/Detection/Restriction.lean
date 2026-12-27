import BabaiDiameter.Detection.Dichotomy

/-! Soluble kernels and short generators survive passage to a suitable subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch

theorem soluble [Group.IsSolvable q.ker] {H : Subgroup G} (f : H →* L)
    (inc : ∀ x : H, f x = 1 → q x = 1) : Group.IsSolvable f.ker := by
  let g := (H.subtype.comp f.ker.subtype).codRestrict q.ker
    (fun x => MonoidHom.mem_ker.mpr (inc _ (MonoidHom.mem_ker.mp x.2)))
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (Subtype.ext (congrArg q.ker.subtype e))
  exact Group.isSolvable_of_isSolvable_injective inj

theorem soluble_restrict [Group.IsSolvable q.ker] (H : Subgroup G) :
    Group.IsSolvable (q.comp H.subtype).ker :=
  soluble (q:=q) _ fun _ e => e

theorem soluble_comap [Group.IsSolvable q.ker] (A : Subgroup P) :
    Group.IsSolvable (q.subgroupComap A).ker :=
  soluble (q:=q) _ fun _ e => congrArg Subtype.val e

theorem smaller [Finite G] (small : log (Nat.card G) ≤ X) (H : Subgroup G) :
    log (Nat.card H) ≤ X :=
  (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr H.card_le_card_group)).trans small

abbrev spanBall (V : BallSystem G) (s : ℝ) := Subgroup.closure (V.sets s : Set G)

theorem generates [Finite G] [Fintype (spanBall V s)]
    (small : log (Nat.card G) ≤ X) (sn : 0 ≤ s) :
    Layers.Generating (V.restrict (spanBall V s)) ((V.restrict (spanBall V s)).sets s) s X := by
  refine ⟨smaller small _,sn,Finset.Subset.refl _,?_⟩
  have e : ((V.restrict (spanBall V s)).sets s : Set (spanBall V s)) =
      (spanBall V s).subtype ⁻¹' (V.sets s : Set G) := Set.ext fun _ => V.mem_restrict
  rw [e]
  exact Subgroup.closure_preimage_eq_top _

theorem span_lift [Fintype (spanBall V s)] (a : Lifts.Lift V s q) :
    Lifts.Lift (V.restrict (spanBall V s)) s (q.comp (spanBall V s).subtype) := by
  intro z
  obtain ⟨x,hx,e⟩ := a z
  exact ⟨⟨x,subset_closure hx⟩,V.mem_restrict.mpr hx,e⟩

end BabaiDiameter.Detection
