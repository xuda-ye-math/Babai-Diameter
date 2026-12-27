module

public import CFSG.LocalAnalysis.ShultStronglyClosedTI.SuzukiModelPointStructureBasic

public noncomputable section

namespace CFSG.ShultStronglyClosedTI.SuzukiModel

open CFSG.Blueprint CFSG.LieType.Ree CFSG.Open
open scoped LinearAlgebra.Projectivization

structure SuzukiPointAction (G X : Type*) [Group G] [MulAction G X] (q : ℕ) (α β : X)
    (U T : Subgroup G) : Prop where
  card_eq : Nat.card X = q ^ 2 + 1
  isMultiplyPretransitive : MulAction.IsMultiplyPretransitive G X 2
  ne : α ≠ β
  sup_eq_stabilizer : U ⊔ T = MulAction.stabilizer G α
  stabilizer_le_normalizer : MulAction.stabilizer G α ≤ Subgroup.normalizer (U : Set G)
  inf_eq_bot : U ⊓ T = ⊥
  stabilizer_inf_stabilizer : MulAction.stabilizer G α ⊓ MulAction.stabilizer G β = T
  isCyclic : IsCyclic T
  card_T : Nat.card T = q - 1
  exists_sylow : ∃ P : Sylow 2 G, (P : Subgroup G) = U
  card_U : Nat.card U = q ^ 2
  regular : ∀ x y : X, x ≠ α → y ≠ α → ∃! g : U, (g : G) • x = y
  stronglyEmbedded : fusionStronglyEmbedded (MulAction.stabilizer G α)
  involution_mem_center : ∀ g ∈ MulAction.stabilizer G α, orderOf g = 2 →
    g ∈ U ∧ ∀ h ∈ U, h * g = g * h
  ncard_involutions : {g | g ∈ MulAction.stabilizer G α ∧ orderOf g = 2}.ncard = q - 1
  exists_elemAbelian : ∃ E : Subgroup G, E ≤ U ∧ IsElemAbelian 2 E ∧ Nat.card E = q
  swap : ∀ w : G, w • α = β → w • β = α → orderOf w = 2 ∧ ∀ t ∈ T, w * t * w⁻¹ = t⁻¹

section Model

variable {a : ℕ} {K : Type} [Field K] [Finite K]

theorem suzukiPointAction_suzukiGroup
    (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    SuzukiPointAction (suzukiGroup a K) (suzukiOmegaSub hK) (2 ^ (2 * a + 1))
      ⟨suzukiInfty K, suzukiInfty_mem_suzukiOmega a K⟩
      ⟨suzukiLine a K 0 0, suzukiLine_mem_suzukiOmega a K 0 0⟩ (suzukiU a K) (suzukiT a K) := by
  have hB : MulAction.stabilizer (suzukiGroup a K)
      (⟨suzukiInfty K, suzukiInfty_mem_suzukiOmega a K⟩ : suzukiOmegaSub hK) = suzukiB a K :=
    (suzuki_ovoid_stabilizer hK).2
  have hval : ∀ (g : suzukiGroup a K) (x : suzukiOmegaSub hK),
      ((g • x : suzukiOmegaSub hK) : ℙ K (Fin 4 → K)) = g • (x : ℙ K (Fin 4 → K)) :=
    fun g x => SubMulAction.val_smul g x
  refine
    { card_eq := ?_
      isMultiplyPretransitive := (suzuki_ovoid_double_transitivity hK).2.2.1
      ne := fun h => suzukiLine_ne_suzukiInfty (a := a) 0 0 (congrArg Subtype.val h).symm
      sup_eq_stabilizer := hB.symm
      stabilizer_le_normalizer := hB ▸ sup_le Subgroup.le_normalizer (suzukiT_le_normalizer hK)
      inf_eq_bot := suzukiU_inf_suzukiT hK
      stabilizer_inf_stabilizer := by
        rw [SubMulAction.stabilizer_of_subMul, SubMulAction.stabilizer_of_subMul]
        exact suzuki_two_point_stabilizer hK
      isCyclic := isCyclic_suzukiT
      card_T := (suzuki_borel_structure hK).2.2.1
      exists_sylow := exists_sylow_eq_suzukiU hK
      card_U := (suzuki_unipotent_structure hK).2.1
      regular := fun x y hx hy => ?_
      stronglyEmbedded := hB ▸ fusionStronglyEmbedded_suzukiB hK
      involution_mem_center := fun g hg hord => ?_
      ncard_involutions := hB ▸ ncard_involutions_suzukiB hK
      exists_elemAbelian :=
        ⟨suzukiZ0 a K, suzukiZ0_le_suzukiU, isElemAbelian_suzukiZ0 hK, card_suzukiZ0 hK⟩
      swap := fun w h₁ h₂ => ?_ }
  · rw [← (suzuki_ovoid_unipotent_action hK).2.2.2.2.2.2, ← Nat.card_coe_set_eq]
    rfl
  · have hx' : (x : ℙ K (Fin 4 → K)) ∈ suzukiOmega a K \ {suzukiInfty K} :=
      ⟨x.2, fun h => hx (Subtype.ext h)⟩
    have hy' : (y : ℙ K (Fin 4 → K)) ∈ suzukiOmega a K \ {suzukiInfty K} :=
      ⟨y.2, fun h => hy (Subtype.ext h)⟩
    obtain ⟨g, hg, huniq⟩ := (suzuki_ovoid_unipotent_action hK).2.2.2.2.2.1 _ hx' _ hy'
    refine ⟨g, Subtype.ext (by rw [hval]; exact hg), fun g' hg' => huniq g' ?_⟩
    beta_reduce at hg' ⊢
    rw [← hval, hg']
  · rw [hB] at hg
    obtain ⟨v, -, rfl⟩ := (mem_suzukiB_and_orderOf_eq_two_iff hK).1 ⟨hg, hord⟩
    refine ⟨suzukiSElt_mem_suzukiU a K 0 v, fun h hh => ?_⟩
    obtain ⟨u, w, rfl⟩ := (mem_suzukiU_iff hK).1 hh
    exact (suzukiSElt_zero_commute hK v u w).symm
  · have h₁' := congrArg Subtype.val h₁
    have h₂' := congrArg Subtype.val h₂
    rw [hval] at h₁' h₂'
    exact ⟨orderOf_eq_two_of_swap hK h₁' h₂', fun t ht => conj_eq_inv_of_swap hK h₁' h₂' ht⟩

theorem faithfulSMul_suzukiOmegaSub
    (ha : 1 ≤ a) (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    FaithfulSMul (suzukiGroup a K) (suzukiOmegaSub hK) :=
  (suzuki_ovoid_faithful ha hK).2

end Model

namespace SuzukiPointAction

variable {G X : Type*} [Group G] [MulAction G X] {q : ℕ} {α β : X} {U T : Subgroup G}

theorem le_stabilizer_left (h : SuzukiPointAction G X q α β U T) :
    U ≤ MulAction.stabilizer G α :=
  h.sup_eq_stabilizer ▸ le_sup_left

end SuzukiPointAction

end CFSG.ShultStronglyClosedTI.SuzukiModel
