import BabaiDiameter.TransferCost.Parameters

/-! Fitting all the polynomial costs inside a single model scale. -/
set_option autoImplicit false
namespace BabaiDiameter.TransferCost
open Subgroup FactorAction Coordinates Records Layers Visible
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {V : BallSystem G} {s t r X L C k a : ℝ} {S : Finset G}
  {b : ℕ} {ι : Type u} {T : ι → Type u} [∀ i, Group (T i)] {i j : ι}
  {q : G →* MulAut (∀ i, T i)} {w : ∀ i, T i} {M : Set ι}

theorem allowance (degree : Expenses.DegreeBound.{u} C) (c : 1 ≤ C)
    (outer : Passes.OuterIndex.{u} b) :
    ∃ K : ℝ, ∀ {k X : ℝ}, Regime k X → K ≤ k →
      ∃ L : ℝ, Params.{u} C X L ∧ L^6 ≤ radiusScale k X := by
  obtain ⟨m,g⟩ := Passes.polynomial degree c outer
  obtain ⟨n,f⟩ := cheap.{u} c
  let N := m+n+7
  refine ⟨((N*6:ℕ):ℝ),fun {k X} h le => ⟨X^N,?_,?_⟩⟩
  · have big : 10 ≤ X := by linarith only [h.large]
    have hi := pow_le_pow_right₀ h.xpos (by unfold N; omega : 7 ≤ N)
    have huge : 20000*X^6 ≤ X^N := by
      apply le_trans _ hi
      rw [pow_succ' X 6]
      exact mul_le_mul_of_nonneg_right (by linarith only [h.large]) (by positivity)
    have l := le_self_pow₀ h.xpos (by decide : (6:ℕ) ≠ 0)
    exact ⟨c,big,by linarith only [l,huge,big],huge,
      Passes.Generation.mono (g h) (pow_le_pow_right₀ h.xpos (by unfold N; omega)),
      (f X big).mono (pow_le_pow_right₀ h.xpos (by unfold N; omega))⟩
  · rw [← pow_mul]
    exact h.dominates le

namespace Params
variable (p : Params.{u} C X L)
include p

theorem xpos : 0 < X := by linarith only [p.big]

theorem large : 10 ≤ L := by linarith only [p.linear,p.big]

theorem one : 1 ≤ L := by linarith only [p.large]

theorem volume (h : Large C X G) : log X ≤ log (Nat.card G) := by
  have b : 1 ≤ log X := by
    have q := Vtlean.NonVN.half_le_log_two
    have z := log_le_log (by norm_num : (0:ℝ)<2^2) (by linarith only [p.big] : (2:ℝ)^2 ≤ X)
    rw [log_pow,Nat.cast_ofNat] at z
    linarith
  have a : 1 ≤ 10^16*C := by linarith only [p.cc]
  exact (le_self_pow₀ b (by decide : (2:ℕ) ≠ 0)).trans
    ((le_mul_of_one_le_left (sq_nonneg _) a).trans h.2.le)

end Params

end BabaiDiameter.TransferCost
