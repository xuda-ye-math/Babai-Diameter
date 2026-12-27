import BabaiDiameter.Decay.Center
import BabaiDiameter.Decay.Endpoints

/-! Both the column and row constraints save a uniform factor of 64. -/
set_option autoImplicit false
namespace BabaiDiameter.Decay
open Incidence Incidence.Port Mixing Module Submodule Natural Flags Observe Vtlean.NonVN
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

def Limited (ρ : H →* (V ≃ₗ[K] V)) (μ : Law H) (C : Port → Submodule K V)
    (A : (Port → H) → Port → H) : Prop :=
  ∀ (i : Port) (U W : Submodule K V),
    (triple μ).ex (fun g => dim (C i ⊓ combine ρ (A g) i U W)) ≤ (dim U + dim W)/64

variable [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H}
  (pos : 0 < (finrank K V:ℝ)) (s : Spread ρ μ)
  {y : Port → H} (tiny : ∀ i, Tiny ρ (y i))
include pos s tiny

theorem column_bound : Limited ρ μ (fun i => col ρ (y i)) (front y) := by
  intro i U W
  have e : (dim U + dim W)/128 ≤ (dim U + dim W)/64 := by
    linarith only [dim_nn U,dim_nn W]
  cases i with
  | first => exact (start pos s U W (tiny first)).trans e
  | last => exact (finish pos s U W (tiny last)).trans e
  | middle =>
    by_cases lo : dim U ≤ finrank K V / 256
    · exact center U W pos s (tiny middle) lo
    apply Law.ex_le_const
    intro g
    apply le_trans (dim_mono inf_le_left)
    change weight ρ (y middle) ≤ _
    have h := tiny middle
    unfold Tiny at h
    linarith only [h,lo,dim_nn W,pos]

theorem row_bound : Limited (dual ρ) μ (fun i => row ρ (y i)) (rear y) := by
  have h := column_bound (ρ:=dual ρ) (y:=reverseY y) (by rwa [dual_dim]) s.dual
    (fun i => (tiny (rev i)).dual_inv)
  intro i U W
  have k := h (rev i) W U
  rw [add_comm (dim W),← reverse_law μ,Law.ex_map] at k
  simp only [col,reverseY,rev_rev,combine,left_rev,right_rev] at k
  simp only [row,combine,rear_front]
  simpa only [sup_comm] using k


end BabaiDiameter.Decay
