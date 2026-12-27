import BabaiDiameter.Flags.Transform

/-! Solving a three-term vertex equation gives a pair of incoming flag bounds. -/
set_option autoImplicit false
namespace BabaiDiameter.Flags
open Incidence Incidence.Port Mixing Module Submodule Natural
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

def Balance (ρ : H →* (V ≃ₗ[K] V)) (A B : FieldAt b H) (D : Edge b → Module.End K V) : Prop :=
  ∀ v : Vertex b, let F := fun i => changeBasis ρ (A v i) (B v i) (D (edge v i))
    F first + F middle + F last = 0

theorem reorder {M : Type*} [AddCommGroup M] (F : Port → M)
    (eq : F first + F middle + F last = 0) (i : Port) :
    F i + (F (left i) + F (right i)) = 0 := by
  exact Eq.trans (by cases i <;> simp only [left,right] <;> abel) eq

variable {ρ : H →* (V ≃ₗ[K] V)} {A B : FieldAt b H} {D : Edge b → Module.End K V}

def part (ρ : H →* (V ≃ₗ[K] V)) (A B : FieldAt b H) (D : Edge b → Module.End K V)
    (v : Vertex b) (i j : Port) :=
  changeBasis ρ ((A v i)⁻¹ * A v j) ((B v i)⁻¹ * B v j) (D (edge v j))

theorem Balance.solve (eq : Balance ρ A B D) (v : Vertex b) (i : Port) :
    D (edge v i) = -(part ρ A B D v i (left i) + part ρ A B D v i (right i)) := by
  have h := reorder (fun j => changeBasis ρ (A v j) (B v j) (D (edge v j))) (eq v) i
  have p := congrArg (changeBasis ρ (A v i)⁻¹ (B v i)⁻¹) h
  rw [change_add,change_cancel,change_add,change_change,change_change] at p
  have z : changeBasis ρ (A v i)⁻¹ (B v i)⁻¹ 0 = 0 := by simp [changeBasis]
  rw [z] at p
  exact eq_neg_of_add_eq_zero_left p

theorem Balance.incoming_fit (eq : Balance ρ A B D) {U : FieldAt b (ℕ → Submodule K V)}
    {W : FieldAt b (ℕ → Submodule K (Dual K V))} {j k : ℕ}
    (fits : ∀ v i, Fits (D (edge v i)) (U v i j) (W v i k)) (v : Vertex b) (i : Port) :
    Fits (D (edge v i)) (incoming ρ (A v) U v i j) (incoming (dual ρ) (B v) W v i k) := by
  have each (s : Port) := fits (cross v s) s
  simp only [edge_cross] at each
  rw [eq.solve v i]
  exact Fits.neg (Fits.sum (Fits.change ρ (each (left i)) _ _) (Fits.change ρ (each (right i)) _ _))


end BabaiDiameter.Flags
