import BabaiDiameter.LogLog.QuantumQuotientCorner

/-! Round the symmetrized compressions by the polar decomposition.
Only a comparison with one short representative per product is needed. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace QuotientCorner

variable {G Q K J : Type} [Group G] [Group Q] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] {V : BallSystem G} {q : G →* Q} {Ω : Finset Q}
  {L : G → Matrix K K ℂ} {W : Matrix K J ℂ} {r ε : ℝ}
  (d : QuotientCorner V q Ω L W r ε)

theorem aligned_small {a : G} (ha : a ∈ V.sets r) :
    (L a * W - W * d.symm (q a)).opNorm ≤ 3*ε :=
  d.aligned (V.mono (by linarith only [d.radius]) ha) ((d.image _).mpr ⟨a,ha,rfl⟩)

theorem aligned_product {a b : G} (ha : a ∈ V.sets r) (hb : b ∈ V.sets r) :
    (L (a*b) * W - W * (d.symm (q a) * d.symm (q b))).opNorm ≤ 7*ε := by
  have hab : a*b ∈ V.sets (3*r) :=
    V.mono (by linarith only [d.radius]) (V.mul d.radius d.radius ha hb)
  have app := d.model.approx a (d.short ha) b (d.short hb) hab
  have hq := (d.image (q b)).mpr ⟨b,hb,rfl⟩
  apply (opNorm_sub_le_add_sub _ (L a * L b * W) _).trans
  rw [← Matrix.sub_mul,Matrix.mul_assoc,← Matrix.mul_assoc W]
  apply le_trans (add_le_add
    ((opNorm_mul_le_left _ (opNorm_le_one_of_isometry d.iso)).trans app)
    (opNorm_sub_le_add_sub _ (L a * W * d.symm (q b)) _))
  rw [Matrix.mul_assoc (L a) W,← Matrix.mul_sub,opNorm_unitary_mul
    (d.model.unitary _ (d.short ha)),← Matrix.mul_assoc,← Matrix.sub_mul]
  have h := (opNorm_mul_le_left _ (d.contract _ hq)).trans (d.aligned_small ha)
  linarith only [h,d.aligned_small hb]

theorem approx (x : Q) (hx : x ∈ Ω) (y : Q) (hy : y ∈ Ω) (hxy : x*y ∈ Ω) :
    (d.symm (x*y) - d.symm x * d.symm y).opNorm ≤ 10*ε := by
  obtain ⟨a,ha,rfl⟩ := (d.image _).mp hx
  obtain ⟨b,hb,rfl⟩ := (d.image _).mp hy
  rw [← map_mul] at hxy ⊢
  have hab : a*b ∈ V.sets (2*r) := by rw [two_mul]; exact V.mul d.radius d.radius ha hb
  rw [← opNorm_isometry_mul d.iso,Matrix.mul_sub]
  apply (opNorm_sub_le_add_sub _ (L (a*b)*W) _).trans
  rw [opNorm_sub_comm (W * d.symm (q (a*b)))]
  exact (add_le_add (d.aligned hab hxy) (d.aligned_product ha hb)).trans_eq (by ring)

include d in
theorem round [Nonempty J] (small : 10*ε < 1) :
    ∃ N : Q → Matrix J J ℂ, LocalModel Ω (4*(10*ε)) N ∧
      ∀ a ∈ V.sets r, (L a * W - W * N (q a)).opNorm ≤ 13*ε := by
  obtain ⟨N,hN,h⟩ := round_local d.symm d.one d.inv
    (mul_nonneg (by norm_num) d.model.nonneg) small d.id d.adjoint d.contract d.approx
  refine ⟨N,hN,?_⟩
  intro a ha
  apply (opNorm_sub_le_add_sub _ (W * d.symm (q a)) _).trans
  rw [← Matrix.mul_sub,opNorm_isometry_mul d.iso,opNorm_sub_comm (d.symm _)]
  exact (add_le_add (d.aligned_small ha) (h _ ((d.image _).mpr ⟨a,ha,rfl⟩))).trans_eq (by ring)

include d in
theorem trace_estimate {N : Q → Matrix J J ℂ}
    (near : ∀ a ∈ V.sets r, (L a * W - W * N (q a)).opNorm ≤ 13*ε)
    {a : G} (ha : a ∈ V.sets r) :
    ‖(N (q a)).trace‖ ≤ ‖(Wᴴ * L a * W).trace‖ + 13*ε*Fintype.card J := by
  apply change_trace
  have c := (opNorm_conjTranspose W).trans_le (opNorm_le_one_of_isometry d.iso)
  have h := (opNorm_mul_le_right c _).trans (near a ha)
  rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,d.iso,Matrix.one_mul,
    opNorm_sub_comm] at h
  exact h

end QuotientCorner
end BabaiDiameter.LogLog.Quantum
