import BabaiDiameter.Flags.Basic

/-! Both the incoming and the updated flags decrease with the level. -/
set_option autoImplicit false
namespace BabaiDiameter.Flags
open Incidence Incidence.Port Mixing Module Submodule Natural
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
variable (ρ : H →* (V ≃ₗ[K] V)) (C : FieldAt b (Submodule K V)) (A : FieldAt b H)
  (l : ℕ) (v : Vertex b) (i : Port)

theorem combine_mono (a : Port → H) {U W Y Z : Submodule K V} (le : U ≤ Y) (le' : W ≤ Z) :
    combine ρ a i U W ≤ combine ρ a i Y Z :=
  sup_le_sup (Submodule.map_mono le) (Submodule.map_mono le')

theorem flag_le (j : ℕ) : flag ρ C A l v i (j+1) ≤ flag ρ C A l v i j := by
  induction l generalizing j v i with
  | zero => simp [flag]
  | succ l ih =>
    have inc (k : ℕ) : incoming ρ (A v) (flag ρ C A l) v i (k+1) ≤
        incoming ρ (A v) (flag ρ C A l) v i k :=
      combine_mono _ _ _ (ih _ _ _) (ih _ _ _)
    cases j with
    | zero => rw [flag_zero]; exact le_top
    | succ j =>
      rw [flag_next,flag_next]
      exact sup_le_sup (inc _) (inf_le_inf_left _ (inc j))

theorem incoming_le (j : ℕ) :
    incoming ρ (A v) (flag ρ C A l) v i (j+1) ≤ incoming ρ (A v) (flag ρ C A l) v i j :=
  combine_mono _ _ _ (flag_le _ _ _ _ _ _ _) (flag_le _ _ _ _ _ _ _)


end BabaiDiameter.Flags
