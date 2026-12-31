import BabaiDiameter.LogLog.DepthData
import BabaiDiameter.Length.Soluble

/-! In the abelian case transitivity makes the action regular, and a
normalizing point stabilizer embeds in the automorphisms of that action. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth.Normalizer
open Real Subgroup Equiv
open scoped commutatorElement

noncomputable def depth (P : ℝ) (l : ℕ) :=
  3*(l-1) + Length.total (10*(1+log P)^2)

def Statement (P : ℝ) (l : ℕ) :=
  ∀ {J : Type} [Finite J] (V B : Subgroup (Perm J)) (y : J),
    (∀ z : J, ∃ v ∈ V, v y = z) → B ≤ normalizer (V:Set (Perm J)) →
    (∀ b ∈ B, b y = y) → Group.IsSolvable B → Layers.term V l = ⊥ →
    (Nat.card J:ℝ) ≤ P → Layers.term B (depth P l) = ⊥

variable {J : Type} {V B : Subgroup (Perm J)} {y : J}

private theorem regular (trans : ∀ z : J, ∃ v ∈ V, v y = z)
    (ab : Layers.term V 1 = ⊥) :
    Function.Injective (fun v : V => v.val y) := by
  have comm (x u : V) : x.val * u.val = u.val * x.val := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    apply mem_bot.mp
    rw [← ab]
    exact commutator_mem_commutator x.property u.property
  intro x v same
  change x.val y = v.val y at same
  apply Subtype.ext
  apply Perm.ext
  intro z
  obtain ⟨u,hu,rfl⟩ := trans z
  rw [← Perm.mul_apply,← Perm.mul_apply,comm x ⟨u,hu⟩,comm v ⟨u,hu⟩,
    Perm.mul_apply,Perm.mul_apply,same]

private theorem faithful (trans : ∀ z : J, ∃ v ∈ V, v y = z)
    (norm : B ≤ normalizer (V:Set (Perm J))) (fix : ∀ b ∈ B, b y = y) :
    Function.Injective (V.normalizerMonoidHom.comp (inclusion norm)) := by
  intro x b same
  apply Subtype.ext
  apply Perm.ext
  intro z
  obtain ⟨u,hu,rfl⟩ := trans z
  have eq := congrArg Subtype.val (DFunLike.congr_fun same (⟨u,hu⟩ : V))
  change x.val * u * x.val⁻¹ = b.val * u * b.val⁻¹ at eq
  have point := congrArg (fun f : Perm J => f y) eq
  have inv (g : B) : g.val⁻¹ y = y := Perm.inv_eq_iff_eq.mpr (fix g g.property).symm
  simpa only [Perm.mul_apply,inv] using point

theorem base {l : ℕ} (lo : l ≤ 1) {P : ℝ} : Statement P l := by
  intro J finite V B y trans norm fix sol done size
  have ab : Layers.term V 1 = ⊥ := bot_unique ((Layers.decreasing V lo).trans done.le)
  have v : (Nat.card V:ℝ) ≤ P :=
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ (regular trans ab))).trans size
  have b : Nat.card B ≤ Nat.card (MulAut V) :=
    Nat.card_le_card_of_injective _ (faithful trans norm fix)
  have le : log (Nat.card B) ≤ 10*(1+log P)^2 := by
    calc
      _ ≤ log (Nat.card (MulAut V)) :=
        log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr b)
      _ ≤ 2 * log (Nat.card V)^2 := Layers.automorphisms V
      _ ≤ _ := by
        have h := log_le_log (Nat.cast_pos.mpr Nat.card_pos) v
        have z := Layers.card_log V
        gcongr <;> linarith
  unfold depth
  rw [Nat.sub_eq_zero_of_le lo,mul_zero,zero_add,← Layers.inside,
    Length.end_at le,Subgroup.map_bot]

end BabaiDiameter.LogLog.Depth.Normalizer
