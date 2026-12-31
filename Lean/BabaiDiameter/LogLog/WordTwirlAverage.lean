import BabaiDiameter.LogLog.QuantumSupplyOrdered

/-! A translation estimate for an average only needs matrix norm bounds
on the two supports, including when the local model has an arbitrary extension. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum.WordTwirl
open Matrix Real Vtlean.NonVN
open scoped ComplexOrder MatrixOrder Classical

variable {G I : Type} [Fintype G] [Fintype I]
  {μ ν : _root_.Law G} {δ ε : ℝ} {M : G → Matrix I I ℂ}

omit [Fintype I] in
theorem avg_congr {N : G → Matrix I I ℂ} (same : ∀ z ∈ μ.support, M z = N z) :
    avg μ M = avg μ N := by
  rw [← mean_avg,← mean_avg]
  exact mean_congr μ same

theorem support_distance (op : ∀ z, z ∈ μ.support ∨ z ∈ ν.support → (M z).opNorm ≤ 1)
    (dist : statDist μ ν ≤ δ) : (avg μ M - avg ν M).opNorm ≤ 2*δ := by
  let N (z : G) := if z ∈ μ.support ∨ z ∈ ν.support then M z else 0
  have bound (z : G) : (N z).opNorm ≤ 1 := by
    unfold N
    split
    · exact op _ (by assumption)
    · rw [opNorm_zero]
      exact zero_le_one
  have left : avg μ M = avg μ N := avg_congr (fun _ h => (ite_eq_left (.inl h)).symm)
  have right : avg ν M = avg ν N := avg_congr (fun _ h => (ite_eq_left (.inr h)).symm)
  rw [left,right]
  exact avg_law_distance bound dist

variable [DecidableEq I] {U Q : Matrix I I ℂ}

theorem forward_comm {f : G → G} (u : U ∈ unitaryGroup I ℂ) (q : Q.opNorm ≤ 1)
    (unit : ∀ z ∈ μ.support, M z ∈ unitaryGroup I ℂ ∧ M (f z) ∈ unitaryGroup I ℂ)
    (near : ∀ z ∈ μ.support, (M (f z) - U*M z).opNorm ≤ ε)
    (dist : statDist (μ.map f) μ ≤ δ) :
    let A := avg μ (fun z => M z * Q * (M z)ᴴ)
    (A*U-U*A).opNorm ≤ 2*ε+2*δ := by
  let F (z : G) := M z * Q * (M z)ᴴ
  let A := avg μ F
  have op (z : G) (hz : z ∈ (μ.map f).support ∨ z ∈ μ.support) : (F z).opNorm ≤ 1 := by
    have hu : M z ∈ unitaryGroup I ℂ := by
      rcases hz with hz|hz
      · obtain ⟨y,hy,rfl⟩ := Law.mem_support_map.mp hz
        exact (unit y hy).2
      · exact (unit z hz).1
    rw [show F z = _ from rfl,opNorm_mul_unitary _
      (show (M z)ᴴ ∈ unitaryGroup I ℂ from Unitary.star_mem hu),opNorm_unitary_mul hu]
    exact q
  have localBound (z : G) (hz : z ∈ μ.support) : (U*F z*Uᴴ - F (f z)).opNorm ≤ 2*ε := by
    have t : U*F z*Uᴴ = (U*M z)*Q*(U*M z)ᴴ := by
      unfold F
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [t,opNorm_sub_comm]
    exact op_conj_difference (unit z hz).2 ((unitaryGroup I ℂ).mul_mem u (unit z hz).1)
      q (near z hz)
  have close : (U*A*Uᴴ - avg (μ.map f) F).opNorm ≤ 2*ε := by
    have eq : U*A*Uᴴ = avg μ (fun z => U*F z*Uᴴ) := by
      simp only [A,avg,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [eq,avg_map]
    exact avg_op_distance localBound
  change (A*U-U*A).opNorm ≤ _
  rw [← opNorm_mul_unitary _ (show Uᴴ ∈ unitaryGroup I ℂ from Unitary.star_mem u),
    Matrix.sub_mul,Matrix.mul_assoc _ U,show U*Uᴴ = 1 from u.2,Matrix.mul_one,opNorm_sub_comm]
  exact (opNorm_sub_le_add_sub _ (avg (μ.map f) F) _).trans
    (add_le_add close (support_distance op dist))

end BabaiDiameter.LogLog.Quantum.WordTwirl
