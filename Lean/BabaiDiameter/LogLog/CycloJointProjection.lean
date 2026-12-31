import BabaiDiameter.LogLog.CycloJointEstimate

/-! Integral projection for a commuting family of rational shifts. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Polynomial Cyclo.Joint

theorem joint_projection {E G : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] {D Z : ℕ}
    (d2 : 2 ≤ D) (large : 10^10 ≤ Z) (small : D^1000 ≤ Z)
    (dim : Module.finrank ℂ E ≤ 2*Z) (S : Set G) (gen : Subgroup.closure S = ⊤)
    (U : G →* Module.End ℂ E) (comm : ∀ g k, Commute (U g) (U k))
    (freq : ∀ w : List G, (∀ x ∈ w, x ∈ S) → w.length ≤ Z^5 →
      ∃ A : Finset ℂ, A.card ≤ D ∧
        (∀ z ∈ A, 1 ≤ orderOf z ∧ orderOf z ≤ 2*D^2) ∧
        (∀ z, Module.End.HasEigenvalue (U w.prod) z ↔ z ∈ A) ∧
        (∀ z, Module.End.maxGenEigenspace (U w.prod) z ≤ LinearMap.ker ((U w.prod - z • 1)^D))) :
    ∃ (w : List G) (n : ℕ) (P : ℤ[X]), (∀ x ∈ w, x ∈ S) ∧
      w.length ≤ D^10 ∧ 1 ≤ n ∧ n ≤ 2*D^2 ∧ P.natDegree ≤ 10*D^6 ∧
      let A := U w.prod
      let J := aeval A P
      J ≠ 0 ∧ (∀ g, (U g)^n * J = J) ∧
      (∃ z : ℂ, IsPrimitiveRoot z n ∧ ∃ x, J x ≠ 0 ∧ A (J x) = z • J x) ∧
      (∀ (v : E →ₗ[ℂ] ℂ) (x : E) (δ : ℝ), 0 ≤ δ →
        (∀ i : ℕ, i ≤ Z^6 → ‖v ((A^i) x)‖ ≤ δ) → ‖v (J x)‖ ≤ (D:ℝ)^34 * δ) ∧
      (n = 1 → ∀ (v : E →ₗ[ℂ] ℂ) (x : E) (δ : ℝ), 0 ≤ δ →
        (∀ i : ℕ, i ≤ Z^6 → ‖v ((A^i) x)‖ ≤ δ) → ‖v (J x)‖ ≤ δ) := by
  obtain ⟨μ,n,h,d,covers⟩ := strongest d2 large small dim gen comm freq
  obtain ⟨w,letters,len,ord,x,hx,nz⟩ := d.witness
  obtain ⟨c,P,sel,unit⟩ := select_exact d2 d.hn d.top d.dep.pos d.hd
  have ne := d.nonzero sel ord hx nz
  refine ⟨w,n,P,letters,len,d.hn,d.top,sel.deg,?_,covers.period comm sel w.prod,
    ⟨μ w.prod,IsPrimitiveRoot.iff_orderOf.mpr ord,x,ne,d.ordinary sel ord hx w.prod⟩,
    covers.estimate d2 large small d comm freq sel letters len,?_⟩
  · intro zero
    exact ne (by rw [zero,LinearMap.zero_apply])
  · intro hn v y δ pos bound
    exact covers.one_estimate d2 large small d comm freq sel letters len v y δ pos bound (unit hn)

end BabaiDiameter.LogLog
