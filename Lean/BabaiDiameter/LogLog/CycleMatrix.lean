import BabaiDiameter.LogLog.CycleMatrixComparison

/-! The regular cycle cost estimate for complex covariance and precision
matrices. The precision at an edge only depends on that edge. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Cycle

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem spectral_bounds {K m : ℝ} (big : 10^20 ≤ K) (ml : 4 ≤ m) (mu : m ≤ 2*K)
    {D : Matrix J J ℂ} (lo : (1/(100*m^3)) • (1:Matrix J J ℂ) ≤ D)
    (hi : D ≤ (100*m) • (1:Matrix J J ℂ)) :
    D.PosDef ∧ (1/K^4) • (1:Matrix J J ℂ) ≤ D ∧ D ≤ (1000*K) • (1:Matrix J J ℂ) := by
  have mp : 0 < m := by linarith only [ml]
  have p : (0:Matrix J J ℂ) ≤ 1 := zero_le_one
  exact ⟨(Matrix.PosDef.one.smul (by positivity)).of_le lo,
    (smul_le_smul_of_nonneg_right (spectral_floor big ml mu) p).trans lo,
    hi.trans (smul_le_smul_of_nonneg_right (by linarith only [mu,big]) p)⟩

end Cycle

open BabaiDiameter.LogLog.Quantum.Cycle in
theorem cycle_matrix {G I J : Type} [Group G] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (U : G →* Matrix I I ℂ)
    (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (W : Matrix I J ℂ) (iso : Wᴴ*W = 1)
    {K : ℝ} (big : 10^20 ≤ K) {t : ℕ} (tl : 2 ≤ t) (tu : (t:ℝ) ≤ K)
    (q : ℕ → ℝ) (c : ℕ → ℂ) (α b : ℝ)
    (scalar : let m := 2*t
      q 0 = 1 ∧ q 1 = α ∧ q (m-1) = α ∧ 0 ≤ α ∧ α < 1 ∧
      1/(100*(m:ℝ)^3) ≤ 1-α ∧
      (∀ i < m, 0 ≤ q i ∧ q i ≤ 1 ∧ ‖c i‖ ≤ 20*Real.log m) ∧
      c 0 = -(b:ℂ) ∧ |b| ≤ 20*Real.log m ∧
      2*Real.log m/m ≤ -Real.log (1-α^2)-b ∧
      ∀ ζ : ℂ, ζ^m = 1 → ∃ y : ℝ, 1/(100*(m:ℝ)^3) ≤ y ∧ y ≤ 100*(m:ℝ) ∧
        (∑ i ∈ Finset.range m, (q i:ℂ)*ζ^i) = (y:ℂ) ∧
        (∑ i ∈ Finset.range m, c i*ζ^i) = (Real.log y:ℂ)) :
    ∃ T : G → Matrix (J ⊕ J) (J ⊕ J) ℂ, (∀ z, (T z).PosDef) ∧
    ∀ (x h : G), x^t = 1 →
      (∀ i : ℕ, 0 < i → i < t → ∀ z, z = x^i ∨ z = h*x^i*h⁻¹ →
        ‖trace (Wᴴ*U z*W)‖ ≤ (Fintype.card J:ℝ)/K^12) →
      (∀ z, z = h ∨ z = h*x⁻¹ →
        (W*Wᴴ*U z-U z*(W*Wᴴ)).frobeniusNorm ≤ Real.sqrt (Fintype.card J:ℝ)/K^20) →
      let A := Matrix.fromBlocks 0 (U (x*h⁻¹)) (U h) 0
      let P := Matrix.fromBlocks W 0 0 W
      let D := Pᴴ*(∑ i ∈ Finset.range (2*t), q i • A^i)*P
      D.PosDef ∧ (1/K^4) • (1:Matrix (J ⊕ J) (J ⊕ J) ℂ) ≤ D ∧
        D ≤ (1000*K) • (1:Matrix (J ⊕ J) (J ⊕ J) ℂ) ∧
        cost D 1 ≤ 100*(Fintype.card J:ℝ)*Real.log (2*t:ℝ) ∧
        (Fintype.card J:ℝ)*Real.log (2*t:ℝ)/t ≤
          cost D 1-cost D (T h)-cost D (T (h*x⁻¹)) := by
  obtain ⟨start,first,last,ap,s,sa,bc,cz,hb,gain,spec⟩ := scalar
  have isP := double_isometry iso
  let T (z : G) := Cycle.precision (edge U z) (double W) α
  have edgespec (z : G) := edge_precision (edge U z) (edge_unitary U uni z)
    (edge_star U z) (double W) isP (edge_trace U z W) ap s
  refine ⟨T,fun z => (edgespec z).1,?_⟩
  intro x h xt reg leak
  have mp : 0 < 2*t := by omega
  have ml : 4 ≤ ((2*t:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ 2*t by omega)
  have mu : ((2*t:ℕ):ℝ) ≤ 2*K := by push_cast; linarith only [tu]
  have p : 0 < ((2*t:ℕ):ℝ) := Nat.cast_pos.mpr mp
  have ha := turn_unitary U uni x h
  have period := turn_period U x h xt
  obtain ⟨lo,hi,logdet⟩ := log_compression (turn U x h) ha mp period q c
    (by positivity : 0 < 1/(100*((2*t:ℕ):ℝ)^3)) spec (double W) isP
  obtain ⟨pos,low,high⟩ := spectral_bounds big ml mu lo hi
  have small := turn_trace U x h W reg
  have bound (i : ℕ) (hi : i < 2*t) := And.intro (bc i hi).1 (bc i hi).2.1
  have tr := trace_estimate isP small mp q start bound
  have det := (log_estimate isP small mp c b cz (fun i hi => (bc i hi).2.2)).trans logdet
  have both := match_edges isP small q bound ha period (by omega) first last (edges U uni x h)
    (edge_leak U W h (leak _ (Or.inl rfl)))
    (edge_leak U W (h*x⁻¹) (leak _ (Or.inr rfl)))
  obtain ⟨a,z⟩ := compare_cost big ml mu ap sa s hb gain tr det both
    (edgespec h).2 (edgespec (h*x⁻¹)).2
  rw [Fintype.card_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a z
  refine ⟨pos,low,high,a.trans_eq ?_,le_trans ?_ z⟩
  · ring
  exact le_of_eq (by ring)

end BabaiDiameter.LogLog.Quantum
