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

/-- The quantity T(C). Existence of a minimizing state is proved below. -/
def minCoeff (M : G → Matrix I I ℂ) (C : Finset G) : ℝ :=
  sInf (maxCoeff M C '' states I)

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

theorem maxCoeff_witness (h : ∃ x ∈ C, x ≠ 1) :
    ∃ x ∈ C, x ≠ 1 ∧ maxCoeff M C ρ = ‖coefficient M ρ x‖ := by
  obtain ⟨x,hx,ne⟩ := h
  have mem : (C.erase 1).Nonempty := ⟨x, mem_erase.mpr ⟨ne,hx⟩⟩
  rw [maxCoeff, dite_eq_left mem]
  obtain ⟨y,hy,eq⟩ := exists_mem_eq_sup' mem (fun y => ‖coefficient M ρ y‖)
  exact ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1,eq⟩

theorem maxCoeff_nonneg : 0 ≤ maxCoeff M C ρ := by
  unfold maxCoeff
  split
  · next he =>
    obtain ⟨x,hx,eq⟩ := exists_mem_eq_sup' he (fun y => ‖coefficient M ρ y‖)
    exact eq.ge.trans' (norm_nonneg _)
  · exact le_rfl

theorem maxCoeff_empty (h : ∀ x ∈ C, x = 1) : maxCoeff M C ρ = 0 :=
  le_antisymm (maxCoeff_le le_rfl (fun x hx ne => (ne (h x hx)).elim)) maxCoeff_nonneg

theorem maxCoeff_mono (h : C ⊆ D) : maxCoeff M C ρ ≤ maxCoeff M D ρ :=
  maxCoeff_le maxCoeff_nonneg (fun _ hx ne => le_maxCoeff (h hx) ne)

theorem maxCoeff_continuous : Continuous (maxCoeff M C) := by
  change Continuous fun ρ => maxCoeff M C ρ
  by_cases he : (C.erase 1).Nonempty
  · simp only [maxCoeff, dite_eq_left he]
    exact Continuous.finset_sup'_apply (f := fun x ρ => ‖coefficient M ρ x‖) he
      fun _ _ => (continuous_id.matrix_mul continuous_const).matrix_trace.norm
  · simp only [maxCoeff, dite_eq_right he]
    exact continuous_const

variable [Nonempty I]

theorem minCoeff_attained (M : G → Matrix I I ℂ) (C : Finset G) :
    ∃ ρ ∈ states I, maxCoeff M C ρ = minCoeff M C ∧ ∀ σ ∈ states I, minCoeff M C ≤ maxCoeff M C σ := by
  obtain ⟨ρ,hρ,least⟩ := states_compact.exists_isMinOn states_nonempty
    (maxCoeff_continuous (M := M) (C := C)).continuousOn
  have eq : minCoeff M C = maxCoeff M C ρ := by
    apply IsLeast.csInf_eq
    refine ⟨⟨ρ,hρ,rfl⟩, ?_⟩
    rintro _ ⟨σ,hσ,rfl⟩
    exact least hσ
  exact ⟨ρ,hρ,eq.symm,fun _ hσ => eq.trans_le (least hσ)⟩

theorem minCoeff_le_max (h : ρ ∈ states I) : minCoeff M C ≤ maxCoeff M C ρ := by
  obtain ⟨_,_,_,lower⟩ := minCoeff_attained M C
  exact lower ρ h

theorem minCoeff_nonneg : 0 ≤ minCoeff M C := by
  obtain ⟨_,_,eq,_⟩ := minCoeff_attained M C
  exact maxCoeff_nonneg.trans_eq eq

theorem minCoeff_empty (h : ∀ x ∈ C, x = 1) : minCoeff M C = 0 := by
  obtain ⟨_,_,eq,_⟩ := minCoeff_attained M C
  exact eq.symm.trans (maxCoeff_empty h)

theorem minCoeff_mono (h : C ⊆ D) : minCoeff M C ≤ minCoeff M D := by
  obtain ⟨_,hρ,eq,_⟩ := minCoeff_attained M D
  exact ((minCoeff_le_max hρ).trans (maxCoeff_mono h)).trans_eq eq

theorem minCoeff_le_iff (ht : 0 ≤ t) : minCoeff M C ≤ t ↔
    ∃ ρ ∈ states I, ∀ x ∈ C, x ≠ 1 → ‖coefficient M ρ x‖ ≤ t := by
  constructor
  · intro le
    obtain ⟨ρ,hρ,eq,_⟩ := minCoeff_attained M C
    exact ⟨ρ,hρ,fun _ hx ne => (le_maxCoeff hx ne).trans (eq.trans_le le)⟩
  · rintro ⟨_,hρ,bound⟩
    exact (minCoeff_le_max hρ).trans (maxCoeff_le ht bound)

omit [Nonempty I] in
theorem minCoeff_congr (h : ∀ x ∈ C, x ≠ 1 → M x = N x) : minCoeff M C = minCoeff N C := by
  have eq : maxCoeff M C = maxCoeff N C := by
    funext ρ
    apply le_antisymm
    · refine maxCoeff_le maxCoeff_nonneg fun x hx ne => ?_
      simpa only [coefficient, h x hx ne] using
        (le_maxCoeff (M := N) (ρ := ρ) hx ne)
    · refine maxCoeff_le maxCoeff_nonneg fun x hx ne => ?_
      simpa only [coefficient, h x hx ne] using
        (le_maxCoeff (M := M) (ρ := ρ) hx ne)
  rw [minCoeff, minCoeff, eq]

end
end BabaiDiameter
