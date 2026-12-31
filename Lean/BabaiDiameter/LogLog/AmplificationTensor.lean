import BabaiDiameter.LogLog.Approx

/-! Kronecker products add local multiplication errors and multiply normalized traces. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Amplification
open Matrix Real
open scoped Kronecker

variable {G I J : Type} [Group G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Ω : Finset G} {ε δ : ℝ} {M : G → Matrix I I ℂ} {N : G → Matrix J J ℂ}

theorem tensor_unit {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (a : A ∈ unitaryGroup I ℂ) (b : B ∈ unitaryGroup J ℂ) :
    A ⊗ₖ B ∈ unitaryGroup (I × J) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
    show A * Aᴴ = 1 from a.2, show B * Bᴴ = 1 from b.2, one_kronecker_one]

omit [DecidableEq I] [DecidableEq J] in
theorem tensor_error {A C : Matrix I I ℂ} {B D : Matrix J J ℂ}
    (left : C.opNorm ≤ 1) (right : B.opNorm ≤ 1) :
    (A ⊗ₖ B - C ⊗ₖ D).opNorm ≤ (A - C).opNorm + (B - D).opNorm := by
  have l : A ⊗ₖ B - C ⊗ₖ B = (A - C) ⊗ₖ B := by
    ext i j
    simp only [Matrix.sub_apply, kroneckerMap_apply, sub_mul]
  have r : C ⊗ₖ B - C ⊗ₖ D = C ⊗ₖ (B - D) := by
    ext i j
    simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]
  apply (opNorm_sub_le_add_sub _ (C ⊗ₖ B) _).trans
  rw [l, r, opNorm_kronecker, opNorm_kronecker]
  exact add_le_add (mul_le_of_le_one_right (opNorm_nonneg _) right)
    (mul_le_of_le_one_left (opNorm_nonneg _) left)

theorem tensor_model (a : LocalModel Ω ε M) (b : LocalModel Ω δ N) :
    LocalModel Ω (ε + δ) (fun g => M g ⊗ₖ N g) := by
  refine ⟨Nonempty.map2 Prod.mk a.dimension b.dimension, add_nonneg a.nonneg b.nonneg, a.one, a.inv,
    fun g hg => tensor_unit (a.unitary g hg) (b.unitary g hg), ?_, ?_, ?_⟩
  · rw [a.identity, b.identity, one_kronecker_one]
  · intro g hg
    rw [conjTranspose_kronecker, a.adjoint _ hg, b.adjoint _ hg]
  intro x hx y hy xy
  rw [← mul_kronecker_mul]
  have h := opNorm_le_one_of_unitary (mul_mem (a.unitary _ hx) (a.unitary _ hy))
  exact (tensor_error h (b.norm_le xy)).trans
    (add_le_add (a.approx _ hx _ hy xy) (b.approx _ hx _ hy xy))

theorem tensor_power [Nonempty I] (localM : LocalModel Ω ε M) (n : ℕ) (pos : 1 ≤ n) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (N : G → Matrix J J ℂ), Fintype.card J = Fintype.card I ^ n ∧
      LocalModel Ω (n * ε) N ∧ ∀ g, (N g).trace = (M g).trace ^ n := by
  induction n, pos using Nat.le_induction with
  | base =>
    refine ⟨I, inferInstance, inferInstance, inferInstance, M, (pow_one _).symm, ?_,
      fun _ => (pow_one _).symm⟩
    rwa [Nat.cast_one, one_mul]
  | succ n _ ih =>
    obtain ⟨J, fj, dj, nj, N, card, h, tr⟩ := ih
    refine ⟨J × I, inferInstance, inferInstance, inferInstance, fun g => N g ⊗ₖ M g, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, card, pow_succ]
    · rw [Nat.cast_succ, add_mul, one_mul]
      exact tensor_model h localM
    · intro g
      rw [trace_kronecker, tr, pow_succ]

end BabaiDiameter.LogLog.Amplification
