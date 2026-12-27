import BabaiDiameter.Sharing.Amount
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

open Blocks Phases
theorem columns [DecidableEq J] [Fintype J] [DecidableEq I]
    {M : G → Matrix I I ℂ} {V : BallSystem G} {s Y : ℝ} {σ : G → Equiv.Perm J}
    {χ : J → G → ℂˣ} {E : Set G}
    (na : ∀ i, ¬ IsMulCommutative (T i)) (h : Columns.Setting V s Y D M e σ χ)
    (w : Columns.Window V s Y D E)
    {A : Subgroup (Columns.Target χ E)}
    (v : Visible T A m (fun u => u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ 1))) :
    (Nat.card ι:ℝ)*b ≤ 128 * Fintype.card I * log (2*Fintype.card I)^2 := by
  have := h.finite_target w
  obtain ⟨p,f,l,t⟩ := v.data
  choose u a k using t
  have low (i) : b ≤ 8 * Blocks.weight e (fun j => (u i).val j ≠ 1) :=
    k i (fun c => (a i).2 (Subtype.ext c))
  have high (j) : (({i | (u i).val j ≠ 1} : Set ι).ncard:ℝ) ≤ 16 * log (2*Fintype.card I)^2 := by
    have := h.finite w j
    let g := (Pi.evalMonoidHom (fun j => MulAut (Columns.colGroup χ j E)) j).comp A.subtype
    apply (by_label na f l a g).trans
    exact automorphism_cost ((h.order w j).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (dim_le (e:=e) j) 2)))
  exact (add_weight (R:=fun i j => (u i).val j ≠ 1) low high).trans_eq (by ring)

end BabaiDiameter.Sharing
