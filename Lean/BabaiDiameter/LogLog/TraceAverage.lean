import BabaiDiameter.LogLog.TraceCut

/-! Conjugation averages on a short ball. The estimate for the boundary
is relative to the Frobenius norm of the input. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Trace
open Matrix Real Finset Balance Motion
open scoped ComplexOrder
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]

variable {A C : Finset G} {M : G → Matrix I I ℂ} {B : Matrix I I ℂ} {e : ℝ}

omit [Group G] [DecidableEq I] in
theorem sum_frob (A : Finset G) (F : G → Matrix I I ℂ)
    (h : ∀ g ∈ A, (F g).frobeniusNorm ≤ e) :
    (∑ g ∈ A, F g).frobeniusNorm ≤ A.card * e := by
  apply (frobeniusNorm_sum_le _ _).trans
  simpa [nsmul_eq_mul] using (sum_le_sum h)

def mean (A : Finset G) (M : G → Matrix I I ℂ) (B : Matrix I I ℂ) :=
  (A.card:ℂ)⁻¹ • ∑ g ∈ A, rot (M g) B

omit [Group G] [DecidableEq I] in
theorem mean_pos (A : Finset G) (M : G → Matrix I I ℂ) (p : B.PosSemidef) :
    (mean A M B).PosSemidef := by
  unfold mean
  apply PosSemidef.smul
  · exact posSemidef_sum _ fun g _ => p.mul_mul_conjTranspose_same (M g)
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)

omit [Group G] in
theorem mean_properties (h : 0 < A.card) (u : ∀ g ∈ A, M g ∈ unitaryGroup I ℂ)
    (bal : ∀ g ∈ A, (M g * B - B * M g).frobeniusNorm ≤ e) :
    (mean A M B).trace = B.trace ∧ (mean A M B).opNorm ≤ B.opNorm ∧
    (B-mean A M B).frobeniusNorm ≤ e := by
  have k : (A.card:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have j : 0 < (A.card:ℝ) := by exact_mod_cast h
  have eq : (A.card:ℂ)⁻¹ • ∑ _ ∈ A, B = B := by
    rw [sum_const,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ k]
  unfold mean
  refine ⟨?_,?_,?_⟩
  · rw [trace_smul,trace_sum,sum_congr (rfl : A = A)
      (g:=fun _ => B.trace) (fun i hi => by
        rw [rot,trace_mul_cycle,show (M i)ᴴ * M i = 1 from (u i hi).1,Matrix.one_mul]),
      sum_const,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ k]
  · rw [opNorm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ j]
    apply (opNorm_sum_le _ _).trans
    simpa [nsmul_eq_mul] using (sum_le_sum (s:=A) fun g hg => rot_op (u g hg) B)
  · conv => lhs; arg 1; lhs; rw [← eq]
    rw [← smul_sub,← sum_sub_distrib,frobeniusNorm_smul,norm_inv,Complex.norm_natCast,
      inv_mul_le_iff₀ j]
    apply sum_frob
    intro g hg
    rw [frobeniusNorm_sub_comm,← Balance.comm (u g hg)]
    exact bal g hg

theorem rot_change {U V : Matrix I I ℂ} (u : U ∈ unitaryGroup I ℂ)
    (v : V ∈ unitaryGroup I ℂ) (h : (U - V).opNorm ≤ e) (B : Matrix I I ℂ) :
    (rot U B - rot V B).frobeniusNorm ≤ 2*e*B.frobeniusNorm := by
  unfold rot
  apply (frobeniusNorm_sub_le_add_sub _ (V*B*Uᴴ) _).trans
  rw [← Matrix.sub_mul,← Matrix.sub_mul,right (adj u),← Matrix.mul_sub,← conjTranspose_sub]
  apply (add_le_add (frobeniusNorm_mul_le_opNorm_mul _ _)
    (frobeniusNorm_mul_le_mul_opNorm _ _)).trans
  rw [opNorm_conjTranspose,HS.isometry v]
  linarith only [mul_le_mul_of_nonneg_right h (frobeniusNorm_nonneg B)]

omit [Group G] [DecidableEq I] in
theorem deficit (F : G → Matrix I I ℂ) (ha : A ⊆ C)
    (hf : ∀ g ∈ C, (F g).frobeniusNorm ≤ e) :
    ((∑ i ∈ C, F i) - ∑ i ∈ A, F i).frobeniusNorm ≤ ((C.card:ℝ)-A.card)*e := by
  classical
  rw [← sum_sdiff_eq_sub ha,← Nat.cast_sub (card_le_card ha),← card_sdiff_of_subset ha]
  exact sum_frob _ F fun _ h => hf _ (mem_sdiff.mp h).1

theorem mean_comm {Ω : Finset G} {ε : ℝ} (h : LocalModel Ω ε M)
    (ha : 0 < A.card) (ac : A ⊆ C) (co : C ⊆ Ω)
    (small : (C.card:ℝ) ≤ (1+e)*A.card) (prec : ε ≤ e)
    {x : G} (hx : x ∈ Ω) (left : ∀ g ∈ A, x*g ∈ C) (B : Matrix I I ℂ) :
    (M x * mean A M B - mean A M B * M x).frobeniusNorm ≤ 4*e*B.frobeniusNorm := by
  let F := fun g => rot (M g) B
  have u := h.unitary x hx
  have j : 0 < (A.card:ℝ) := by exact_mod_cast ha
  have b (g) (hg : g ∈ C) : (F g).frobeniusNorm ≤ B.frobeniusNorm :=
    (rotated (h.unitary _ (co hg)) _).le
  let f := (Equiv.mulLeft x).toEmbedding
  have sub : A.map f ⊆ C := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hy
    exact left g hg
  have df := deficit F sub b
  rw [card_map,sum_map] at df
  have approx :
      ((∑ i ∈ A, F (f i)) - ∑ i ∈ A, rot (M x) (F i)).frobeniusNorm ≤
        A.card * (2*e*B.frobeniusNorm) := by
    rw [← sum_sub_distrib]
    apply sum_frob
    intro i hi
    unfold F
    rw [← rot_mul]
    exact rot_change (h.unitary _ (co (left i hi)))
      (mul_mem u (h.unitary _ (co (ac hi))))
      ((h.approx x hx i (co (ac hi)) (co (left i hi))).trans prec) _
  rw [Balance.comm u,mean,rot,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,
    frobeniusNorm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ j,
    Matrix.mul_sum,Matrix.sum_mul,frobeniusNorm_sub_comm]
  apply (frobeniusNorm_sub_le_add_sub _ (∑ i ∈ C, F i) _).trans
  rw [frobeniusNorm_sub_comm _ (∑ i ∈ C, F i)]
  apply (add_le_add (deficit F ac b)
    (frobeniusNorm_sub_le_add_sub _ (∑ i ∈ A, F (f i)) _)).trans
  apply (add_le_add le_rfl (add_le_add df approx)).trans
  linarith only [mul_le_mul_of_nonneg_right small (frobeniusNorm_nonneg B)]

end BabaiDiameter.LogLog.Trace
