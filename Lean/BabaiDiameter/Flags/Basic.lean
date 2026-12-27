import BabaiDiameter.Incidence.Factors
import BabaiDiameter.Incidence.Branch

/-! Recursive flags on incidences and their transported incoming spaces. -/
set_option autoImplicit false
namespace BabaiDiameter.Flags
open Incidence Incidence.Port Mixing Module Submodule Natural
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

def combine (ρ : H →* (V ≃ₗ[K] V)) (a : Port → H) (i : Port) (U W : Submodule K V) :=
  act ρ ((a i)⁻¹ * a (left i)) U ⊔ act ρ ((a i)⁻¹ * a (right i)) W

def raiseFlag (C : Submodule K V) (N : ℕ → Submodule K V) : ℕ → Submodule K V
  | 0 => ⊤
  | j+1 => N (j+1) ⊔ (C ⊓ N j)

abbrev FieldAt (b : ℕ) (E : Type*) := Vertex b → Port → E

def incoming (ρ : H →* (V ≃ₗ[K] V)) (a : Port → H)
    (F : FieldAt b (ℕ → Submodule K V)) (v : Vertex b) (i : Port) (j : ℕ) :=
  combine ρ a i (F (cross v (left i)) (left i) j) (F (cross v (right i)) (right i) j)

def flag (ρ : H →* (V ≃ₗ[K] V)) (C : FieldAt b (Submodule K V)) (A : FieldAt b H) :
    ℕ → FieldAt b (ℕ → Submodule K V)
  | 0 => fun _ _ j => if j = 0 then ⊤ else ⊥
  | l+1 => fun v i => raiseFlag (C v i) (incoming ρ (A v) (flag ρ C A l) v i)

variable (ρ : H →* (V ≃ₗ[K] V)) (C : FieldAt b (Submodule K V)) (A : FieldAt b H)
  (l : ℕ) (v : Vertex b) (i : Port)

@[simp] theorem flag_zero : flag ρ C A l v i 0 = ⊤ := by
  cases l <;> simp [flag,raiseFlag]

@[simp] theorem incoming_zero : incoming ρ (A v) (flag ρ C A l) v i 0 = ⊤ := by
  simp [incoming,combine]

theorem flag_next (j : ℕ) :
    flag ρ C A (l+1) v i (j+1) = incoming ρ (A v) (flag ρ C A l) v i (j+1) ⊔
      (C v i ⊓ incoming ρ (A v) (flag ρ C A l) v i j) := rfl


end BabaiDiameter.Flags
