import BabaiDiameter.LogLog.WindowProjection
import BabaiDiameter.LogLog.Approx

/-! Polar correction with the original isometry retained. This also
records the compatibility needed when the table is itself a small ball. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter
open Matrix Real LogLog
open scoped Matrix.Norms.L2Operator
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {ε δ : ℝ} {S T : Finset G}

theorem LocalModel.shrink (h : LocalModel S ε M) (one : 1 ∈ T)
    (inv : ∀ x ∈ T, x⁻¹ ∈ T) (inc : T ⊆ S) (le : ε ≤ δ) : LocalModel T δ M :=
  ⟨h.dimension,h.nonneg.trans le,one,inv,fun _ hx => h.unitary _ (inc hx),h.identity,
    fun _ hx => h.adjoint _ (inc hx),
    fun _ hx _ hy xy => (h.approx _ (inc hx) _ (inc hy) (inc xy)).trans le⟩

theorem LocalModel.relax (h : LocalModel S ε M) (le : ε ≤ δ) : LocalModel S δ M :=
  h.shrink h.one h.inv (Finset.Subset.refl _) le

theorem Separated.mono (h : Separated S ε M) (inc : T ⊆ S) (le : δ ≤ ε) : Separated T δ M :=
  fun _ hx ne z hz => le.trans (h _ (inc hx) ne z hz)

theorem UnitaryAction.lifted_projection (U : UnitaryAction G I) {E : Matrix I I ℂ}
    (adm : Admissible S) (proj : IsStarProjection E) (ne : E ≠ 0)
    (small : δ^2 < 1) (almost : ∀ x ∈ S, U.leak E x ≤ δ) (sep : U.Separates S ε E) :
    ∃ N : G → Matrix (Fin E.rank) (Fin E.rank) ℂ,
      LocalModel S (4*δ^2) N ∧ Separated S (ε-δ^2) N ∧ Lifted S (δ+δ^2) N := by
  have pos : 0 < E.rank := Nat.pos_of_ne_zero (mt rank_eq_zero_iff.mp ne)
  let : Nonempty (Fin E.rank) := Fin.pos_iff_nonempty.mp pos
  obtain ⟨W,iso,span⟩ := proj.exists_isometry
  have scalar : Separated S ε (U.compress W) := by
    intro x hx nx z hz
    rw [U.compress_scalar iso span]
    exact (sep x hx nx z hz).le
  obtain ⟨N,h,sp,close⟩ := polar_model (U.compress W) small (sq_nonneg _) adm.unit adm.inv
    (U.compress_one iso) (U.compress_inv W) (U.compress_norm iso)
    (fun x hx y hy => U.compress_error iso span (almost x hx) (almost y hy)) scalar
  refine ⟨N,h,sp,I,inferInstance,inferInstance,U,W,iso,?_⟩
  intro x hx
  apply (opNorm_sub_le_add_sub _ (W*U.compress W x) _).trans
  rw [← Matrix.mul_sub]
  apply add_le_add (corner_error iso span _ _)
  · apply (opNorm_mul_le_right (opNorm_le_one_of_isometry iso) _).trans
    rw [opNorm_sub_comm]
    exact close x hx
  rw [opNorm_sub_comm,opNorm_eq_norm]
  exact almost x hx

end BabaiDiameter
