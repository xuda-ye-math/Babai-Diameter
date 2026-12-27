import BabaiDiameter.Visible.Volume

/-! Uniform polynomial allowances for generation and the small simple factors. -/
set_option autoImplicit false
namespace BabaiDiameter.TransferCost
open Subgroup FactorAction Coordinates Records Layers Visible
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {V : BallSystem G} {s t r X L C k a : ℝ} {S : Finset G}
  {b : ℕ} {ι : Type u} {T : ι → Type u} [∀ i, Group (T i)] {i j : ι}
  {q : G →* MulAut (∀ i, T i)} {w : ∀ i, T i} {M : Set ι}

def Large (C X : ℝ) (H : Type*) [Group H] : Prop :=
  ¬ IsAlternatingCopy H ∧ (10^16*C)*log X^2 < log (Nat.card H)

def Cheap (C X L : ℝ) : Prop :=
  ∀ (H : Type u) [Group H] [Finite H] [IsSimpleGroup H], ¬ IsMulCommutative H →
    log (Nat.card H) ≤ X → ¬ Large C X H → Limit H L

structure Params (C X L : ℝ) : Prop where
  cc : 1 ≤ C
  big : 10 ≤ X
  linear : 10*X ≤ L
  overhead : 20000*X^6 ≤ L
  gen : Passes.Generation.{u} X L
  small : Cheap.{u} C X L

theorem cheap (c : 1 ≤ C) : ∃ n : ℕ, ∀ (X : ℝ), 10 ≤ X → Cheap.{u} C X (X^n) := by
  obtain ⟨m,p⟩ := alternating_branch_uniform.{u}
  let n := 2*m+⌈10^17*Real.sqrt (10^16*C)⌉₊
  refine ⟨n,fun X big H _ _ _ na sz h => ?_⟩
  have x : 1 ≤ X := by linarith
  by_cases alt : IsAlternatingCopy H
  · obtain ⟨j,r,⟨e⟩⟩ := alt
    intro A g
    have d := Nat.cast_le (α:=ℝ) |>.mpr (p H j r e A g)
    have l : (scale (Nat.card H):ℝ) ≤ X^2 := by
      apply (Nat.ceil_lt_add_one (card_log H)).le.trans
      nlinarith only [big,sz]
    rw [Nat.cast_pow] at d
    apply (d.trans (pow_le_pow_left₀ (by positivity) l m)).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ x (Nat.le_add_right _ _)
  have low : log (Nat.card H) ≤ (10^16*C)*log X^2 := le_of_not_gt fun g => h ⟨alt,g⟩
  exact Passes.small_limit na x (by positivity) low
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _)))

theorem Cheap.mono (h : Cheap.{u} C X L) (l : L ≤ r) : Cheap.{u} C X r :=
  fun H _ _ _ na sz p A g => (h H na sz p A g).trans l

end BabaiDiameter.TransferCost
