import BabaiDiameter.Flags.Equation

/-! If the two terminal flags vanish then the edge discrepancy is zero. -/
set_option autoImplicit false
namespace BabaiDiameter.Flags
open Incidence Incidence.Port Mixing Module Submodule Natural
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
variable {ρ : H →* (V ≃ₗ[K] V)} {A B : FieldAt b H} {D : Edge b → Module.End K V}
variable [FiniteDimensional K V] {C : FieldAt b (Submodule K V)} {R : FieldAt b (Submodule K (Dual K V))}
  (eq : Balance ρ A B D) (base : ∀ v i, Fits (D (edge v i)) (C v i) (R v i))
include eq base

theorem Balance.propagate {l j k : ℕ} (le : j+k ≤ l+1) (v : Vertex b) (i : Port) :
    Fits (D (edge v i)) (flag ρ C A l v i j) (flag (dual ρ) R B l v i k) := by
  induction l generalizing v i j k with
  | zero =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [flag_zero]
      exact Fits.top _ _
    · have hk : k = 0 := by omega
      rw [hk,flag_zero]
      exact Fits.whole _ _
  | succ l ih =>
    cases j with
    | zero => rw [flag_zero]; exact Fits.top _ _
    | succ j =>
      cases k with
      | zero => rw [flag_zero]; exact Fits.whole _ _
      | succ k =>
        rw [flag_next,flag_next]
        have p : j+(k+1) ≤ l+1 := by omega
        have q : j+1+k ≤ l+1 := by omega
        exact Fits.merge (incoming_le _ _ _ _ _ _ k) (base v i)
          (eq.incoming_fit (fun u s => ih p u s) v i)
          (eq.incoming_fit (fun u s => ih q u s) v i)

theorem Balance.recover {l j k : ℕ} (le : j+k ≤ l+1) {v : Vertex b} {i : Port}
    (col : flag ρ C A l v i j = ⊥) (row : flag (dual ρ) R B l v i k = ⊥) :
    D (edge v i) = 0 := by
  have h := eq.propagate base le v i
  rw [col,row] at h
  exact h.zero


end BabaiDiameter.Flags
