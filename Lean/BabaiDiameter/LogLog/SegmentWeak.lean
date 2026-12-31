import BabaiDiameter.LogLog.SegmentWeakIterate

/-! A nontrivial short word with small displacement in the exact representation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Real Matrix
open scoped ComplexOrder MatrixOrder commutatorElement

theorem weak_word {G I J X : Type} [Group G] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (V : BallSystem G) (U : G →* Matrix J J ℂ)
    (uni : ∀ x, U x ∈ unitaryGroup J ℂ) (W : Matrix J I ℂ) (iso : Wᴴ*W=1)
    {a ε : ℝ} (ap : 0 ≤ a) (ep : 0 ≤ ε) (M : G → Matrix I I ℂ)
    (unit : ∀ x ∈ V.sets a, M x ∈ unitaryGroup I ℂ)
    (near : ∀ x ∈ V.sets a, (U x*W-W*M x).frobeniusNorm ≤ ε)
    (μ : Law X) (x : X → G) (good : ∀ i, x i ∈ V.sets a ∧ x i ≠ 1)
    {L m : ℝ} (big : 10 ≤ L) (len : 100*m ≤ L^2) (mp : 1 ≤ m) (n : ℕ)
    (pass : ∀ y ∈ V.sets ((8:ℝ)^n*a), y ≠ 1 →
      ∃ g ∈ V.sets a, 1/m ≤ μ.pr (fun i => ⁅x i,g*y*g⁻¹⁆ ≠ 1))
    (Z : Matrix I I ℂ) (ps : 0 ≤ Z)
    (small : Quantum.mean μ (fun i => (M (x i)-1)*(M (x i)-1)ᴴ) ≤
      (8/L^4) • (1:Matrix I I ℂ)+Z) :
    ∃ y ∈ V.sets ((8:ℝ)^n*a), y ≠ 1 ∧ (U y*W-W).frobeniusNorm ≤
      (8:ℝ)^n*ε + Real.sqrt (4*(Fintype.card I:ℝ)/L^(2*n:ℕ)+100*m*Z.trace.re) := by
  obtain ⟨y,A,ny,f,h⟩ := Weak.iterate V U uni W ap ep M unit near μ x good big len mp n
    pass Z ps small
  exact ⟨y,f.mem,ny,(f.finish iso).trans (add_le_add_right (Real.le_sqrt_of_sq_le h) _)⟩

end BabaiDiameter.LogLog.Bridge
