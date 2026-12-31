import BabaiDiameter.LogLog.OrderSelect
import BabaiDiameter.LogLog.OrderMean
import BabaiDiameter.LogLog.OrderReplicas
import BabaiDiameter.LogLog.OrderAvailable

/-! The covariance and the edge estimates are applied to the same
finite prior after the regularity restriction. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Real Matrix Gauss MeasureTheory
open scoped Classical ComplexOrder MatrixOrder

variable {G I J Λ : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Λ] {K F d : ℝ} {t : ℕ}

set_option maxHeartbeats 650000 in
theorem rotation (B : Finset G) (μ : Law Λ) (X H : Λ → G)
    (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (W : Matrix I J ℂ) (iso : Wᴴ*W=1) (ρ : Matrix I I ℂ) (st : Quantum.State ρ)
    (eq : F = log (B.card:ℝ)) (big : 10^30 ≤ K) (large : K^80 ≤ F)
    (tl : 2 ≤ t) (tu : (t:ℝ) ≤ K)
    (dom : W*Wᴴ ≤ (K^3*(Fintype.card J:ℝ)) • ρ)
    (low : F/10^5 ≤ (Fintype.card J:ℝ)*log (2*t:ℝ))
    (high : (Fintype.card J:ℝ)*log (2*t:ℝ) ≤ F/10^4)
    (uniform : ∀ i, μ.mass i = 1/(Fintype.card Λ:ℝ))
    (inj : Function.Injective (fun i => (H i,H i*(X i)⁻¹)))
    (endpoints : ∀ i, H i ∈ B ∧ H i*(X i)⁻¹ ∈ B ∧ orderOf (X i)=t)
    (loss : 2*F-log (Fintype.card Λ:ℝ) ≤ F/(10^12*t)+1)
    (sparse : ∀ z, μ.pr (fun i => Listed t (X i) (H i) z) ≤ 2*exp (-(F/3)))

    (coeff : ∀ i j z z', Listed t (X i) (H i) z → Listed t (X j) (H j) z' → z ≠ z' →
      ‖trace (ρ*U (z⁻¹*z'))‖ ≤ 1/K^40)
    (ok : ∀ i, ∀ l : ℕ, 0 < l → l < t → ∀ z,
      z = (X i)^l ∨ z = H i*(X i)^l*(H i)⁻¹ →
      ‖trace (Wᴴ*U z*W)‖ ≤ (Fintype.card J:ℝ)/K^12)
    (move : ∀ z ∈ B, (W*Wᴴ*U z-U z*(W*Wᴴ)).frobeniusNorm ≤ √(Fintype.card J:ℝ)/K^20) :
    False := by
  obtain ⟨q,c,α,b,spec⟩ := Quantum.cycle_scalar (m:=2*t) (by omega)
  obtain ⟨T,tp,valid⟩ := Quantum.cycle_matrix U uni W iso
    (by linarith only [big] : 10^20 ≤ K) tl tu q c α b spec
  let P := Quantum.Cycle.double W
  let D (i : Λ) :=
    Pᴴ*(∑ j ∈ Finset.range (2*t), q j • (Quantum.Cycle.turn U (X i) (H i))^j)*P
  have val (i : Λ) := valid (X i) (H i)
    (by rw [← (endpoints i).2.2]; exact pow_orderOf_eq_one _) (ok i)
    (fun z hz => move z (hz.elim (fun e => e.symm ▸ (endpoints i).1)
      (fun e => e.symm ▸ (endpoints i).2.1)))

  have pd : ∀ i, (D i).PosDef := fun i => (val i).1
  obtain ⟨dlim,clim⟩ := envelope (Nat.cast_nonneg _) tl high
  apply benefit μ X H D T B eq big large tl tu low high uniform inj
    (fun i => ⟨(endpoints i).1,(endpoints i).2.1⟩) loss pd tp (fun i => (val i).2.2.2.2)
  apply mixture μ X H D big large tu dlim pd (fun i => (val i).2.1)
    (fun i => (val i).2.2.1) (fun i => (val i).2.2.2.1.trans clim) sparse
  intro ν
  have bound := spec.2.2.2.2.2.2.1
  exact mean U uni W iso ρ st big dom tl tu X H coeff ν q spec.1
    (fun j hj => ⟨(bound j hj).1,(bound j hj).2.1⟩)

end BabaiDiameter.LogLog.Orders
