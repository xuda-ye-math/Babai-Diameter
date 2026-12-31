import BabaiDiameter.LogLog.SegmentEmbedCost

/-! Isometric transfer to an exact action and local multiplication in a bounded density window. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real
open scoped ComplexOrder MatrixOrder

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (U : G →* Matrix J J ℂ) (W : Matrix J I ℂ) (iso : Wᴴ*W=1)
  (M : G → Matrix I I ℂ) (ρ : Matrix I I ℂ) (st : Quantum.State ρ)
  {Ω : Finset G} {ε : ℝ}

include iso in
theorem model (uni : ∀ x, U x ∈ unitaryGroup J ℂ) (m : LocalModel Ω 3 M)
    (near : ∀ x ∈ Ω, (U x*W-W*M x).frobeniusNorm ≤ ε) {b : ℝ} (bp : 0 ≤ b) :
    Screen.Model Ω (3*ε*Real.sqrt b) b M := by
  refine ⟨m,?_⟩
  intro x y v hx hy hxy _ hv
  have err : (M (x*y)-M x*M y).frobeniusNorm ≤ 3*ε := by
    have decomp : W*(M (x*y)-M x*M y) =
        U x*(U y*W-W*M y)+(U x*W-W*M x)*M y-(U (x*y)*W-W*M (x*y)) := by
      rw [map_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [← frobeniusNorm_isometry_mul iso,decomp]
    apply (frobeniusNorm_sub_le _ _).trans
    apply (add_le_add (frobeniusNorm_add_le _ _) (near _ hxy)).trans
    rw [frobeniusNorm_isometry_mul (mem_unitaryGroup_iff'.mp (uni x)),
      frobeniusNorm_mul_coisometry _ (mem_unitaryGroup_iff.mp (m.unitary y hy))]
    linarith only [near _ hx,near _ hy]
  rw [←Matrix.mul_assoc,←Matrix.sub_mul]
  exact (frobeniusNorm_mul_le_mul_opNorm _ _).trans
    (mul_le_mul err ((Real.le_sqrt (opNorm_nonneg _) bp).mpr hv) (opNorm_nonneg _)
      ((frobeniusNorm_nonneg _).trans err))

include iso st in
theorem embed
    (le : ∀ x ∈ Ω, ((U x*W-W*M x)*CFC.sqrt ρ).frobeniusNorm ≤ ε) :
    let P := W*Wᴴ
    let σ := W*ρ*Wᴴ
    IsStarProjection P ∧ P.rank = Fintype.card I ∧ Quantum.State σ ∧ P*σ = σ ∧
      σ.opNorm ≤ ρ.opNorm ∧ ∀ x ∈ Ω, ((1-P)*U x*CFC.sqrt σ).frobeniusNorm ≤ ε ∧
        ‖trace (σ*U x)-trace (ρ*M x)‖ ≤ ε ∧
        ((M x-1)*CFC.sqrt ρ).frobeniusNorm ≤ ((U x-1)*CFC.sqrt σ).frobeniusNorm + ε := by
  intro P σ
  obtain ⟨p,k⟩ := Transfer.projection W iso
  refine ⟨p,k,Transfer.state W iso ρ st,?_,(opNorm_isometry_conj iso ρ).le,?_⟩
  · unfold P σ
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc W Wᴴ W,iso,Matrix.mul_one]
  · exact fun x hx => ⟨Transfer.leakage W iso ρ st _ _ (le x hx),
      Transfer.trace_bound W iso ρ st _ _ (le x hx),Transfer.motion W iso ρ st _ _ (le x hx)⟩

end BabaiDiameter.LogLog.Bridge
