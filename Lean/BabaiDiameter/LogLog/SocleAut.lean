import BabaiDiameter.Records.Automorphisms

/-! Restriction of automorphisms to a self-centralizing socle. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real
namespace SocleAut
open Socle FactorAction

variable {F : Type} [Group F] [Finite F]

theorem faithful (r : Reduced F) :
    Function.Injective (MulAut.conjNormal (H := soc F)) :=
  (MonoidHom.ker_eq_bot_iff _).mp (ker_conj.trans r.centralizer_eq)

omit [Finite F] in
theorem restrict_conj (x : F) :
    MulAut.characteristic (soc F) (MulAut.conj x) = MulAut.conjNormal (H := soc F) x :=
  MulEquiv.ext fun _ => Subtype.ext rfl

theorem inner_injective (r : Reduced F) : Function.Injective (MulAut.conj (G := F)) :=
  fun x y h => faithful r ((restrict_conj x).symm.trans
    ((congrArg (MulAut.characteristic (soc F)) h).trans (restrict_conj y)))

/-- An automorphism fixing the socle pointwise preserves the action of each element on it. -/
theorem restriction (r : Reduced F) :
    Function.Injective (MulAut.characteristic (soc F)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro f hf
  have fixed := MonoidHom.mem_ker.mp hf
  apply Subgroup.mem_bot.mpr
  apply MulEquiv.ext
  intro x
  apply faithful r
  rw [MulAut.one_apply, ← restrict_conj, ← restrict_conj, conj_natural, map_mul, map_mul,
    map_inv, fixed, one_mul, inv_one, mul_one]

variable {ι : Type} [Finite ι] {T : ι → Type} [∀ i, Group (T i)]
  [∀ i, IsSimpleGroup (T i)] (na : ∀ i, ¬ IsMulCommutative (T i))

/-- Every automorphism fixing the factors is determined by its coordinate actions. -/
theorem kernel_embedding :
    ∃ f : (permutation na).ker →* (∀ i, MulAut (T i)), Function.Injective f := by
  let p := permutation na
  have route (i : ι) (x : p.ker) : Route (p.ker.subtype x) i i :=
    (fixed_iff na).mp (Equiv.congr_fun (MonoidHom.mem_ker.mp x.property) i)
  let f := fun i => FactorAction.action p.ker.subtype (route i)
  refine ⟨MonoidHom.pi f, ?_⟩
  intro x y h
  apply Subtype.ext
  apply MulEquiv.ext
  intro u
  funext i
  exact (action_apply (route i) x u).symm.trans
    ((DFunLike.congr_fun (congrFun h i) (u i)).trans (action_apply (route i) y u))

variable [∀ i, Finite (T i)]
include na

theorem product_card :
    Nat.card (MulAut (∀ i, T i)) ≤ Nat.card (∀ i, MulAut (T i)) * (Nat.card ι).factorial := by
  obtain ⟨f, inj⟩ := kernel_embedding na
  rw [← (permutation na).ker.card_mul_index, Subgroup.index_ker, ← Nat.card_perm]
  exact Nat.mul_le_mul (Nat.card_le_card_of_injective f inj)
    (Subgroup.card_le_card_group _)

theorem product_cost {b : ℕ} (outer : Passes.OuterIndex.{0} b) :
    log (Nat.card (MulAut (∀ i, T i))) ≤
      (1 + 3 * (b : ℝ)) * log (Nat.card (∀ i, T i)) + log ((Nat.card ι).factorial) := by
  let := Fintype.ofFinite ι
  apply (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (product_card na))).trans
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')]
  apply add_le_add_left
  rw [Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod,
    log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Records.log_aut outer (na i)

end SocleAut

theorem socle_aut {b : ℕ} (outer : Passes.OuterIndex.{0} b) {F ι : Type}
    [Group F] [Finite F] [Finite ι] {T : ι → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, ¬ IsMulCommutative (T i))
    (r : Socle.Reduced F) (e : (∀ i, T i) ≃* Socle.soc F) :
    log (Nat.card F) ≤ log (Nat.card (MulAut F)) ∧
    log (Nat.card (MulAut F)) ≤ (1 + 3 * (b : ℝ)) * log (Nat.card (Socle.soc F)) +
      log ((Nat.card ι).factorial) := by
  refine ⟨log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr
    (Nat.card_le_card_of_injective _ (SocleAut.inner_injective r))), ?_⟩
  apply (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr
    (Nat.card_le_card_of_injective _ (SocleAut.restriction r)))).trans
  rw [← Nat.card_congr (MulAut.congr e).toEquiv, ← Nat.card_congr e.toEquiv]
  exact SocleAut.product_cost na outer

end BabaiDiameter.LogLog
