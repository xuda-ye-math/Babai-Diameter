import BabaiDiameter.LogLog.QuantumBlocksGreedy

/-! Coarse simultaneous spectral blocks for a commuting diagonal family. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Classical

open Cluster in
theorem blocks {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (ρ : Matrix I I ℂ) (st : State ρ) («λ'» : A → I → ℂ)
    (uni : ∀ a i, ‖«λ'» a i‖ = 1) {m d : ℝ} (big : 10^10 ≤ m)
    (rank : (ρ.rank:ℝ) ≤ 2*d) (size : Real.log (4*d) ≤ m)
    (move : ∀ a, (CFC.sqrt ρ * diagonal («λ'» a) - diagonal («λ'» a) * CFC.sqrt ρ).frobeniusNorm
      ≤ 1/m^300) :
    ∃ (J : Type) (_ : Fintype J) (b : I → J) (Q : J → Matrix I I ℂ) (ζ : J → A → ℂ),
      (∀ i j, (∀ a, «λ'» a i = «λ'» a j) → b i = b j) ∧
      (∀ j, IsStarProjection (Q j)) ∧ (∑ j, ((Q j).rank:ℝ)) ≤ 4*d ∧
      (∀ j a, ‖ζ j a‖ = 1) ∧
      (∑ i, ∑ j, if b i = b j then (0:ℝ) else ‖CFC.sqrt ρ i j‖^2) ≤ 1/m^40 ∧
      (∑ j, ((1-Q j)*mask b j*CFC.sqrt ρ).frobeniusNorm^2) ≤ 1/m^30 ∧
      ∀ a, (∑ i, (ρ i i).re * ‖«λ'» a i-ζ (b i) a‖^2) ≤ 100/m := by
  choose c same cost near using fun a => square_grid st («λ'» a) (uni a) big (move a)
  obtain ⟨up,small,room,_⟩ := reg_bound (rank_low st rank) big size
  obtain ⟨J,ft,b,ident,k,steady⟩ :=
    stop (CFC.sqrt ρ) (Cluster.weight ρ) (Cluster.weight_pos st)
      (Cluster.weight_sum st) big up small room c cost
  obtain ⟨Q,proj,cap,loss⟩ := projections st rank b
  have paid := loss.trans ((mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 4)).trans
    (Cluster.budget big).1)
  choose ζ unit bound using fun a => predict_regularized st rank big size b Q cap paid
    (c a) («λ'» a) (uni a) (near a) (steady a)
  exact ⟨J,ft,b,Q,fun j a => ζ a j,
    fun i j e => ident i j (fun a => same a i j (e a)),
    proj,cap,fun j a => unit a j,k,paid,bound⟩

end BabaiDiameter.LogLog.Quantum
