import BabaiDiameter.Decay.Terminal

/-! A fixed edge is marked with probability at most one part in a thousand. -/
set_option autoImplicit false
namespace BabaiDiameter.Decay
open Incidence Incidence.Port Mixing Module Submodule Natural Flags Observe Vtlean.NonVN
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H}

theorem one_le_dim {U : Submodule K V} (ne : U ≠ ⊥) : 1 ≤ dim U := by
  unfold dim
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp ne)

theorem marked (pos : 0 < (finrank K V:ℝ)) (s : Spread ρ μ)
    {j : ℕ} (d : b = depth (finrank K V)) (k : j = level (finrank K V))
    {Y : Edge b → H} (tiny : ∀ e, Tiny ρ (Y e)) (e : Edge b) :
    (law b μ).pr (fun g => Mark ρ g Y j e) ≤ 1/1000 := by
  have l : (law b μ).ex (fun g => dim (testL ρ g Y j e)) ≤ 1/10^6 :=
    terminal (C:=columns ρ Y) (f:=fun v => front (labels Y v))
      (fun v => column_bound pos s (y:=labels Y v) (fun i => tiny _)) d k e
  have r : (law b μ).ex (fun g => dim (testR ρ g Y j e)) ≤ 1/10^6 :=
    terminal (C:=rows ρ Y) (f:=fun v => rear (labels Y v))
      (fun v => row_bound pos s (y:=labels Y v) (fun i => tiny _))
      (by rwa [dual_dim]) (by rwa [dual_dim]) e
  have h := (law b μ).pr_le_ex (E:=fun g => Mark ρ g Y j e)
    (fun g => add_nonneg (dim_nn (testL ρ g Y j e)) (dim_nn (testR ρ g Y j e)))
    (fun g m => m.elim (fun a => le_add_of_le_of_nonneg (one_le_dim a) (dim_nn _))
      (fun a => le_add_of_nonneg_of_le (dim_nn _) (one_le_dim a)))
  rw [Law.ex_add] at h
  linarith only [l,r,h]


end BabaiDiameter.Decay
