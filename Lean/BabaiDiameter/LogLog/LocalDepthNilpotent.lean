import BabaiDiameter.Layers.Descent
import Mathlib.GroupTheory.Nilpotent

/-! Nilpotent descent. Prime powers in the order bound are kept as such,
so the resulting derived length does not depend on the prime. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.LocalDepth
open Subgroup Real
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G]

theorem nilpotent_of_cuts {C : Subgroup G} [C.Normal] (cuts : Layers.Cuts C) :
    Group.IsNilpotent C := by
  let n := ⌈2 * log (Nat.card G : ℝ)⌉₊
  have stop : Layers.iter C n = ⊥ := by
    apply Layers.stop _ _ _ (Nat.le_ceil _)
    · intro i
      exact cuts _ inferInstance
    · intro i hi
      rw [Layers.iter,hi,commutator_bot_right]
  have sub (k : ℕ) : C.lowerCentralSeries k ≤ Layers.iter C k := by
    induction k with
    | zero => exact le_top
    | succ k ih =>
      rw [lowerCentralSeries_succ,commutator_comm,Layers.iter]
      exact commutator_mono le_rfl ih
  exact (isNilpotent_iff_lowerCentralSeries C).mpr ⟨n,bot_unique ((sub n).trans stop.le)⟩

omit [Finite G] in
private theorem iter_top (k : ℕ) :
    Layers.iter (⊤ : Subgroup G) k = (⊤ : Subgroup G).lowerCentralSeries k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Layers.iter,lowerCentralSeries_succ,ih,commutator_comm]

variable {p : ℕ} [hp : Fact p.Prime]

theorem class_bound {k : ℕ} (pg : IsPGroup p G) (size : Nat.card G ≤ p^k) :
    Group.nilpotencyClass G ≤ k := by
  induction k generalizing G with
  | zero =>
    have := pg.isNilpotent
    rw [pow_zero] at size
    have eq : Nat.card G = 1 := le_antisymm size Nat.card_pos
    exact (Group.nilpotencyClass_zero_iff_subsingleton.mpr
      (Nat.card_eq_one_iff_unique.mp eq).1).le
  | succ k ih =>
    have := pg.isNilpotent
    rcases subsingleton_or_nontrivial G with sub | nt
    · rw [Group.nilpotencyClass_zero_iff_subsingleton.mpr sub]
      exact Nat.zero_le _
    have dvd : p ∣ Nat.card (center G) := (pg.to_subgroup _).card_eq_or_dvd.resolve_left
      (fun h => pg.bot_lt_center.ne' ((center G).eq_bot_iff_card.mpr h))
    have lb := Nat.le_of_dvd Nat.card_pos dvd
    rw [pow_succ,(center G).card_eq_card_quotient_mul_card_subgroup] at size
    have smaller : Nat.card (G ⧸ center G) ≤ p^k :=
      Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ lb).trans size) hp.out.pos
    rw [Group.nilpotencyClass_eq_quotient_center_add_one]
    exact Nat.succ_le_succ (ih (pg.to_quotient _) smaller)

theorem pg_depth {k m : ℕ} (pg : IsPGroup p G) (size : Nat.card G ≤ p^k)
    (room : k + 1 ≤ 2^m) : Subgroup.derivedSeries G m = ⊥ := by
  have := pg.isNilpotent
  have a := Layers.power (⊤ : Subgroup G) m
  rw [Layers.top,iter_top] at a
  apply bot_unique
  exact a.trans (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr
    ((class_bound pg size).trans (by omega))).le

theorem sylow_depth [Group.IsNilpotent G] {m : ℕ}
    (bound : ∀ (q : ℕ) [Fact q.Prime] (P : Sylow q G), Subgroup.derivedSeries P m = ⊥) :
    Subgroup.derivedSeries G m = ⊥ := by
  let F := fun (q : (Nat.card G).primeFactors) (P : Sylow q.val G) => ↥(P : Subgroup G)
  let e := Sylow.directProductOfNormal (G:=G) (fun _ => inferInstance)
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply e.symm.injective
  funext q P
  have : Fact q.val.Prime := ⟨Nat.prime_of_mem_primeFactors q.property⟩
  let proj := (Pi.evalMonoidHom (F q) P).comp
    ((Pi.evalMonoidHom (fun i => ∀ R, F i R) q).comp e.symm.toMonoidHom)
  have h := Subgroup.map_derivedSeries_le_derivedSeries proj m
  rw [bound _ _] at h
  rw [map_one]
  exact Subgroup.mem_bot.mp (h (show proj x ∈ (Subgroup.derivedSeries G m).map proj from ⟨x,hx,rfl⟩))

end BabaiDiameter.LogLog.LocalDepth
