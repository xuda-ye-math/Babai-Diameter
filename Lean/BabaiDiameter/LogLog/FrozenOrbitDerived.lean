import BabaiDiameter.LogLog.FrozenOrbitAction

/-! The last nontrivial derived term admits a short generating set. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}

theorem last_index [Nontrivial G] (sol : Subgroup.derivedSeries G t = ⊥) :
    ∃ i < t, Layers.term (⊤ : Subgroup G) i ≠ ⊥ ∧ Layers.term (⊤ : Subgroup G) (i+1) = ⊥ := by
  rw [← Layers.top] at sol
  induction t with
  | zero => exact (top_ne_bot sol).elim
  | succ t ih =>
    by_cases h : Layers.term (⊤ : Subgroup G) t = ⊥
    · obtain ⟨i,hi,nz,bot⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt hi,nz,bot⟩
    · exact ⟨t,Nat.lt_succ_self _,h,sol⟩

theorem derived_room (large : 10^10 ≤ Z) (depth : (4:ℝ)^t ≤ (Z:ℝ)^10) :
    (4:ℝ)^t * (1 + Layers.overhead 1 Z) ≤ (Z:ℝ)^20 := by
  have e : ⌈2 * (Z:ℝ)⌉₊ = 2*Z := by
    rw [show 2*(Z:ℝ) = (↑(2*Z:ℕ):ℝ) by push_cast; rfl,Nat.ceil_natCast]
  have z : (10:ℝ) ≤ Z := by exact_mod_cast (show 10 ≤ Z by omega)
  have o : 1 + Layers.overhead 1 Z ≤ (Z:ℝ)^10 := by
    unfold Layers.overhead
    rw [e,Nat.cast_mul,Nat.cast_ofNat]
    apply le_trans _ (pow_le_pow_right₀ (show (1:ℝ) ≤ Z by linarith only [z])
      (by decide : 2 ≤ 10))
    nlinarith only [z]
  apply (mul_le_mul depth o (add_nonneg zero_le_one
    (Layers.overhead_nn zero_le_one)) (by positivity)).trans
  rw [← pow_add]

theorem last_term [Finite G] [Nontrivial G] (adm : Admissible T) (large : 10^10 ≤ Z)
    (size : log (Nat.card G) ≤ (Z:ℝ)) (depth : (4:ℝ)^t ≤ (Z:ℝ)^10)
    (sol : Subgroup.derivedSeries G t = ⊥) :
    ∃ C : Subgroup G, C.Normal ∧ IsMulCommutative C ∧ Nontrivial C ∧
      Layers.Controlled (wordBalls T) ((Z:ℝ)^20) C := by
  obtain ⟨i,hi,nz,bot⟩ := last_index sol
  let C := Layers.term (⊤ : Subgroup G) i
  have gen : Layers.Generating (wordBalls T) T 1 Z :=
    ⟨size,zero_le_one,subset_ball le_rfl,adm.generates⟩
  have top : Layers.Controlled (wordBalls T) 1 ⊤ :=
    ⟨T,adm.generates,Finset.coe_subset.mpr (subset_ball le_rfl)⟩
  rw [Layers.succ] at bot
  exact ⟨C,inferInstance,Subgroup.commutator_self_eq_bot_iff.mp bot,
    C.nontrivial_iff_ne_bot.mpr nz,gen.bound zero_le_one top hi.le (derived_room large depth)⟩

end BabaiDiameter.LogLog.Frozen
