import BabaiDiameter.Layers.Halving

/-! A subgroup acting trivially on all minimal normal sections has logarithmic derived length. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

variable [Finite G]

theorem crude [Group.IsSolvable G] {n : ℕ} (le : 2 * log (Nat.card G) ≤ n) :
    Subgroup.derivedSeries G n = ⊥ := by
  apply stop _ _ _ le
  · intro i nz
    rw [Subgroup.derivedSeries_succ]
    exact Group.IsSolvable.commutator_lt_of_ne_bot nz
  · intro i h
    rw [Subgroup.derivedSeries_succ,h,commutator_bot_left]

def Cuts (J : Subgroup G) : Prop :=
  ∀ W : Subgroup G, W.Normal → W ≠ ⊥ → ⁅J,W⁆ < W

theorem end_of_cuts {J : Subgroup G} [J.Normal] (cuts : Cuts J) {l : ℕ}
    (long : 2 * log (Nat.card G) + 1 ≤ (2:ℝ)^l) : term J l = ⊥ := by
  have p : (1:ℕ) ≤ 2^l := Nat.one_le_pow _ _ (by decide)
  have h : 2 * log (Nat.card G) ≤ ((2^l-1:ℕ):ℝ) := by
    rw [Nat.cast_sub p,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    linarith only [long]
  have a := stop (iter J) (fun i => cuts _ inferInstance) (fun i hi => by
    rw [iter,hi,commutator_bot_right]) h
  exact bot_unique ((power J l).trans a.le)

theorem cut_end {n l : ℕ} (cuts : Cuts (Subgroup.derivedSeries G n))
    (long : 2 * log (Nat.card G) + 1 ≤ (2:ℝ)^l) : Subgroup.derivedSeries G (n+l) = ⊥ := by
  rw [← top,add,top]
  exact end_of_cuts cuts long


end BabaiDiameter.Layers
