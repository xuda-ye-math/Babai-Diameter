import BabaiDiameter.Sharing.Movement
import BabaiDiameter.Detection.Limits

/-! The column group order controls the multiplicity of every coordinate in the second product. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}
open Detection
variable [Finite ι] [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)]
  {m : ℕ} {L : Subgroup H} {p : L →* (∀ i, T i)} {b : ℝ}
  {I J : Type*} [Fintype I] {e : I → J}

theorem automorphism_cost [Finite G] {d : ℕ} (t : Nat.card G ≤ 2*d^2) :
    2 * log (Nat.card (MulAut G)) ≤ 16 * log (2*d)^2 := by
  have s : (Nat.card G:ℝ) ≤ (2*d)^2 := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr t
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at h
    nlinarith only [h,sq_nonneg (d:ℝ)]
  have e := log_le_log (Nat.cast_pos.mpr Nat.card_pos) s
  rw [log_pow,Nat.cast_ofNat] at e
  linarith only [Layers.automorphisms G,pow_le_pow_left₀ (Layers.card_log G) e 2]

end BabaiDiameter.Sharing
