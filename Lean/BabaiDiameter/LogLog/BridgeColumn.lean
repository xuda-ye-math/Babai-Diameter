import BabaiDiameter.LogLog.BridgeColumnDrift

/-! The forward variance controls the partition sum from below, whereas
the proxy and the number of possible endpoints bound it from above. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Real Vtlean.NonVN
open scoped RealInnerProductSpace

namespace Column

variable {G ι : Type} [Group G]

theorem mgf {d : ℕ} {μ : Law ι} {b : ι → E d} {τ : ℝ} (tp : 0 < τ)
    (prox : Proxy μ b (τ/2)) (v : E d) (h : ‖v‖ ≤ 1) (t : ℝ) :
    μ.ex (fun i => exp (t*⟪v,b i⟫)) ≤ exp (τ*t^2/4) := by
  have a := prox (t • v)
  simp only [real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at a
  apply a.trans
  rw [exp_le_exp]
  have bnd := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) h (n:=2))
    (mul_nonneg tp.le (sq_nonneg t))
  linarith only [bnd]

theorem optimize {m v τ L : ℝ} (mp : 0 < m) (tp : 0 < τ)
    (bound : ∀ t : ℝ, 0 ≤ t → m*(t*v) ≤ L + m*(τ*t^2/4)) :
    v ≤ √(τ*L/m) := by
  by_cases h : v ≤ 0
  · exact h.trans (Real.sqrt_nonneg _)
  have vp := lt_of_not_ge h
  have test := bound (2*v/τ) (by positivity)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ mp]
  field_simp at test
  linarith only [test]

end Column

theorem column_variance {G ι : Type} [Group G] [Finite G] [Fintype ι] {d : ℕ}
    (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (C : E d →L[ℝ] E d) (op : ‖C‖ ≤ 1)
    (w : E d) (wp : ‖w‖ ≤ 1) (B : Finset G) {ε τ : ℝ} (en : 0 ≤ ε) (tp : 0 < τ)
    (err : ∀ g ∈ B, Real.sqrt (hs2 (C.comp (U g).toContinuousLinearMap-C)) ≤ ε)
    (μ : Law ι) (y : ι → G) (mem : ∀ i, y i ∈ B) (b : ι → E d)
    (center : ∀ i, b i = C (U (y i) w) - ∑ j, μ.mass j • C (U (y j) w))
    (prox : Proxy μ b (τ/2)) (N : ℕ) (np : 1 ≤ N) :
    μ.ex (fun i => ‖b i‖^2) ≤ N*ε*Real.sqrt τ +
      Real.sqrt (τ*Real.log ((Vtlean.NonVN.ball B N).card:ℝ)/N) := by
  rw [add_comm,← sub_le_iff_le_add]
  apply Column.optimize (Nat.cast_pos.mpr np) tp
  intro t ht
  refine Column.compare μ y (fun z i => t*⟪C (U z w),b i⟫) mem N ?_ ?_
  · intro z
    apply Column.mgf tp prox
    apply (C.le_opNorm _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg w) op).trans wp
  intro p hp
  rw [Law.ex_const_mul]
  exact mul_le_mul_of_nonneg_left
    (Column.drift U C w μ y b wp tp err prox en N center p hp) ht

end BabaiDiameter.LogLog.Bridge
