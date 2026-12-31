import BabaiDiameter.Foundations.States

/-! Off-identity weighted coefficients. All assertions are local in the test set.
No values outside it can affect the minimum. -/
set_option autoImplicit false
namespace BabaiDiameter
noncomputable section
open Matrix Finset Classical
variable {G : Type*} [One G] {I : Type*} [Fintype I]

def coefficient (M : G → Matrix I I ℂ) (ρ : Matrix I I ℂ) (x : G) : ℂ :=
  (ρ * M x).trace

def maxCoeff (M : G → Matrix I I ℂ) (C : Finset G) (ρ : Matrix I I ℂ) : ℝ :=
  if h : (C.erase 1).Nonempty then (C.erase 1).sup' h fun x => ‖coefficient M ρ x‖ else 0

variable {M N : G → Matrix I I ℂ} {C D : Finset G} {ρ : Matrix I I ℂ} {x : G} {t : ℝ}

theorem le_maxCoeff (hx : x ∈ C) (ne : x ≠ 1) :
    ‖coefficient M ρ x‖ ≤ maxCoeff M C ρ := by
  have mem : x ∈ C.erase 1 := mem_erase.mpr ⟨ne, hx⟩
  rw [maxCoeff, dite_eq_left (show (C.erase 1).Nonempty from ⟨_, mem⟩)]
  exact le_sup' (fun y => ‖coefficient M ρ y‖) mem

theorem maxCoeff_le (ht : 0 ≤ t) (h : ∀ x ∈ C, x ≠ 1 → ‖coefficient M ρ x‖ ≤ t) :
    maxCoeff M C ρ ≤ t := by
  unfold maxCoeff
  split
  · exact (sup'_le_iff _ _).mpr fun x hx =>
      h x (mem_erase.mp hx).2 (mem_erase.mp hx).1
  · exact ht

theorem maxCoeff_nonneg : 0 ≤ maxCoeff M C ρ := by
  unfold maxCoeff
  split
  · next he =>
    obtain ⟨x,hx,eq⟩ := exists_mem_eq_sup' he (fun y => ‖coefficient M ρ y‖)
    exact eq.ge.trans' (norm_nonneg _)
  · exact le_rfl

theorem maxCoeff_mono (h : C ⊆ D) : maxCoeff M C ρ ≤ maxCoeff M D ρ :=
  maxCoeff_le maxCoeff_nonneg (fun _ hx ne => le_maxCoeff (h hx) ne)

end
end BabaiDiameter
