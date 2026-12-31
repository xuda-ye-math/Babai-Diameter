import BabaiDiameter.LogLog.SegmentSquareLevel

/-! A nonidentity word with small displacement up to a scalar phase. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Squares

variable {I G : Type}

theorem Cloud.extract [Fintype I] [DecidableEq I] (d : Cloud G I) {b : ℝ} {n : ℕ}
    (bound : Upper d.moment (rate n) b) :
    ∃ i ∈ d.μ.support, (delta (d.A i) (d.ζ i)).frobeniusNorm ≤
      √((Fintype.card I:ℝ)/(2:ℝ)^(2^n:ℕ)+b) := by
  have avg := bound.trace
  rw [Cloud.moment,mean_trace] at avg
  obtain ⟨i,hi,small⟩ := d.μ.exists_mem_le_ex (fun i => (quad (delta (d.A i) (d.ζ i))).trace.re)
  refine ⟨i,hi,le_sqrt_of_sq_le ?_⟩
  rw [frobeniusNorm_sq_eq_re_trace,trace_mul_comm,RCLike.re_to_complex]
  apply (small.trans avg).trans
  rw [div_eq_mul_one_div (Fintype.card I:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 8)) (Nat.cast_nonneg _)) le_rfl

end Squares

open Squares in
theorem squares {G I J X : Type} [Group G] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (V : BallSystem G)
    (U : G →* Matrix J J ℂ) (uni : ∀ x, U x ∈ unitaryGroup J ℂ)
    (W : Matrix J I ℂ) (iso : Wᴴ*W=1) {a ε : ℝ} (ap : 0 ≤ a) (ep : 0 ≤ ε)
    (M : G → Matrix I I ℂ) (unit : ∀ x ∈ V.sets a, M x ∈ unitaryGroup I ℂ)
    (near : ∀ x ∈ V.sets a, (U x*W-W*M x).frobeniusNorm ≤ ε)
    (σ : Law G) (short : σ.support ⊆ V.sets a) (n : ℕ)
    (pass : ∀ x ∈ V.sets ((8:ℝ)^n*a), x ≠ 1 → ∀ y ∈ V.sets ((8:ℝ)^n*a), y ≠ 1 →
      9/10 ≤ σ.pr (fun g => ⁅g*x*g⁻¹,y⁆ ≠ 1))
    (μ : Law X) (x : X → G) (ζ : X → ℂ) (good : ∀ i, x i ∈ V.sets a ∧ x i ≠ 1 ∧ ‖ζ i‖=1)
    (Z : Matrix I I ℂ) (ps : 0 ≤ Z)
    (small : Quantum.mean μ (fun i =>
        (M (x i)-ζ i • (1:Matrix I I ℂ)) * (M (x i)-ζ i • (1:Matrix I I ℂ))ᴴ) ≤
      (1/16:ℝ) • (1:Matrix I I ℂ)+Z) :
    ∃ y ∈ V.sets ((8:ℝ)^n*a), y ≠ 1 ∧ ∃ ξ : ℂ, ‖ξ‖=1 ∧
      (U y*W-ξ • W).frobeniusNorm ≤ (8:ℝ)^n*ε +
        Real.sqrt ((Fintype.card I:ℝ)/(2:ℝ)^(2^n:ℕ)+(32:ℝ)^n*Z.trace.re) := by
  let d : Cloud G I := ⟨X,μ,x,fun i => M (x i),ζ⟩
  have fit : d.Fit V U W a ε := by
    intro i _
    obtain ⟨hx,nx,z⟩ := good i
    exact ⟨hx,nx,z,unit _ hx,near _ hx⟩
  have init : Upper d.moment (1/16) Z.trace.re := ⟨Z,ps,le_rfl,small⟩
  have bn : 0 ≤ Z.trace.re := (nonneg_iff_posSemidef.mp ps).re_trace_nonneg
  have letter : ∀ g ∈ σ.support, Word U W g (M g) ε :=
    fun g hg => ⟨unit _ (short hg),near _ (short hg)⟩
  obtain ⟨f,h,b⟩ := Cloud.climb fit init bn ap ep uni short letter n pass
  obtain ⟨i,hi,low⟩ := f.extract b
  obtain ⟨len,ne,phase,w⟩ := h i hi
  exact ⟨f.x i,len,ne,f.ζ i,phase,(w.finish iso _).trans (add_le_add le_rfl low)⟩

end BabaiDiameter.LogLog.Bridge
