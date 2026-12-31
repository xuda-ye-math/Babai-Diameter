import BabaiDiameter.LogLog.TraceSuccess

/-! A local model with an absolute trace deficit. An optional isometric
embedding records compatibility with an exact unitary action. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Matrix Real Finset
open scoped ComplexOrder Kronecker
variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {Ω : Finset G} {M : G → Matrix I I ℂ} {ε δ γ : ℝ}

def Gap (Ω : Finset G) (γ : ℝ) (M : G → Matrix I I ℂ) : Prop :=
  ∀ x ∈ Ω, x ≠ 1 → ‖(M x).trace‖ ≤ (1-γ)*Fintype.card I

omit [DecidableEq I] in
theorem Gap.mono {U : Finset G} (p : Gap Ω γ M) (sub : U ⊆ Ω) (l : δ ≤ γ) :
    Gap U δ M := fun x h n => (p x (sub h) n).trans
  (mul_le_mul_of_nonneg_right (sub_le_sub_left l 1) (Nat.cast_nonneg _))

def Lifted (Ω : Finset G) (δ : ℝ) (M : G → Matrix I I ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (U : UnitaryAction G J) (W : Matrix J I ℂ),
    Wᴴ * W = 1 ∧ ∀ x ∈ Ω, (U.rep x * W - W * M x).opNorm ≤ δ

theorem Lifted.mono {U : Finset G} (p : Lifted Ω γ M) (sub : U ⊆ Ω) (l : γ ≤ δ) :
    Lifted U δ M := by
  obtain ⟨J,f,d,A,W,h,k⟩ := p
  exact ⟨J,f,d,A,W,h,fun x hx => (k x (sub hx)).trans l⟩

omit [DecidableEq I] in
theorem trace_le (A : Matrix I I ℂ) : ‖A.trace‖ ≤ A.opNorm * Fintype.card I := by
  classical
  have b := norm_trace_mul_le_opNorm_mul_traceNorm A 1
  rw [Matrix.mul_one,PosSemidef.one.traceNorm_eq,trace_one] at b
  simpa using b

omit [DecidableEq I] in
theorem change_trace {A B : Matrix I I ℂ} (h : (A-B).opNorm ≤ δ) :
    ‖A.trace‖ ≤ ‖B.trace‖ + δ*Fintype.card I := by
  have a := (trace_le (A-B)).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  rw [trace_sub] at a
  linarith only [a,norm_sub_norm_le A.trace B.trace]

theorem lift_through {N : G → Matrix J J ℂ} {W : Matrix I J ℂ}
    (iso : Wᴴ*W=1) (le : ∀ x∈Ω, (M x*W-W*N x).opNorm ≤ ε)
    (p : Lifted Ω δ M) : Lifted Ω (δ+ε) N := by
  obtain ⟨K,f,d,A,H,h,k⟩ := p
  refine ⟨K,f,d,A,H*W,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Hᴴ H,h,Matrix.one_mul,iso]
  intro x hx
  apply (opNorm_sub_le_add_sub _ (H*(M x*W)) _).trans
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc H,← Matrix.sub_mul,
    Matrix.mul_assoc H, Matrix.mul_assoc H, ← Matrix.mul_sub]
  exact add_le_add ((opNorm_mul_le_left _ (opNorm_le_one_of_isometry iso)).trans (k x hx))
    ((opNorm_mul_le_right (opNorm_le_one_of_isometry h) _).trans (le x hx))

omit [DecidableEq I] in
theorem corner_error {P : Matrix I I ℂ} {W : Matrix I J ℂ}
    (iso : Wᴴ*W=1) (span : W*Wᴴ=P) (A : Matrix I I ℂ)
    (le : (P*A-A*P).opNorm ≤ δ) :
    (A * W - W * (Wᴴ * A * W)).opNorm ≤ δ := by
  have left : P*W=W := by rw [← span,Matrix.mul_assoc,iso,Matrix.mul_one]
  have b := opNorm_mul_le_left (A*P-P*A) (opNorm_le_one_of_isometry iso)
  rw [opNorm_sub_comm (A*P)] at b
  have h := b.trans le
  rw [Matrix.sub_mul,Matrix.mul_assoc A P,left,← span,
    Matrix.mul_assoc W Wᴴ A,Matrix.mul_assoc W] at h
  exact h

theorem round_local [Nonempty I] (T : G → Matrix I I ℂ)
    (one : 1 ∈ Ω) (inv : ∀ x∈Ω, x⁻¹∈Ω) (nn : 0 ≤ δ) (small : δ < 1)
    (id : T 1=1) (adj : ∀ x∈Ω, T x⁻¹=(T x)ᴴ) (op : ∀ x∈Ω, (T x).opNorm ≤ 1)
    (app : ∀ x∈Ω, ∀ y∈Ω, x*y∈Ω → (T (x*y)-T x*T y).opNorm ≤ δ) :
    ∃ N : G → Matrix I I ℂ, LocalModel Ω (4*δ) N ∧ ∀ x∈Ω, (N x-T x).opNorm ≤ δ := by
  have close (x : G) (h : x ∈ Ω) : (1-(T x)ᴴ*T x).opNorm ≤ δ := by
    have a := app _ (inv x h) x h (by rwa [inv_mul_cancel])
    rwa [inv_mul_cancel,id,adj x h] at a
  let N (x) := polarUnitary (T x)
  have near (x : G) (h : x ∈ Ω) : (N x-T x).opNorm ≤ δ :=
    (polar_error _).trans (close _ h)
  refine ⟨N,⟨inferInstance,by positivity,one,inv,fun _ _ => polar_unitary _,?_,?_,?_⟩,near⟩
  · unfold N
    rw [id,polar_one]
  · intro x hx
    unfold N
    rw [adj x hx]
    apply polar_adjoint
    rw [← adj x hx]
    exact (close _ (inv x hx)).trans_lt small
  · intro x hx y hy xy
    have p := (opNorm_mul_sub_mul_le (op x hx)
      (opNorm_le_one_of_unitary (show N y ∈ unitaryGroup I ℂ from polar_unitary _))).trans
      (add_le_add (near x hx) (near y hy))
    apply (opNorm_sub_le_add_sub _ (T (x*y)) _).trans
    have m := opNorm_sub_le_add_sub (T (x*y)) (T x*T y) (N x*N y)
    rw [opNorm_sub_comm (T x*T y)] at m
    linarith only [p,near _ xy,m,app x hx y hy xy]

theorem corner {P : Matrix I I ℂ} {W : Matrix I J ℂ} [Nonempty J]
    (iso : Wᴴ*W=1) (span : W*Wᴴ=P) (modl : LocalModel Ω ε M)
    (le : ∀ x ∈ Ω, (P*M x-M x*P).opNorm ≤ δ) (nn : 0 ≤ δ) (small : ε+δ < 1) :
    ∃ N : G → Matrix J J ℂ, LocalModel Ω (4*(ε+δ)) N ∧
      (∀ x ∈ Ω, (M x*W-W*N x).opNorm ≤ δ+(ε+δ)) ∧
      ∀ x ∈ Ω, (N x-Wᴴ*M x*W).opNorm ≤ ε+δ := by
  have l := opNorm_le_one_of_isometry iso
  have u : Wᴴ.opNorm ≤ 1 := (opNorm_conjTranspose _).trans_le l
  let T (x) := Wᴴ * M x * W
  have id : T 1 = 1 := by unfold T; rw [modl.identity,Matrix.mul_one,iso]
  have adj (x) (h : x ∈ Ω) : T x⁻¹ = (T x)ᴴ := by
    simp only [T,modl.adjoint x h,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have op (x) (h : x ∈ Ω) : (T x).opNorm ≤ 1 :=
    opNorm_mul_le_one (opNorm_mul_le_one u (opNorm_le_one_of_unitary (modl.unitary x h))) l
  have app (x) (hx : x ∈ Ω) (y) (hy : y ∈ Ω) (h : x*y ∈ Ω) :
      (T (x*y)-T x*T y).opNorm ≤ ε+δ := by
    apply (opNorm_sub_le_add_sub _ (Wᴴ*(M x*M y)*W) _).trans
    apply add_le_add
    · unfold T
      rw [← Matrix.sub_mul,← Matrix.mul_sub]
      exact (opNorm_mul_le_left _ l).trans ((opNorm_mul_le_right u _).trans
        (modl.approx x hx y hy h))
    · unfold T
      rw [← Matrix.mul_assoc Wᴴ,Matrix.mul_assoc,Matrix.mul_assoc _ W,← Matrix.mul_sub]
      exact (opNorm_mul_le_right (opNorm_mul_le_one u
        (opNorm_le_one_of_unitary (modl.unitary x hx))) _).trans (corner_error iso span _ (le y hy))

  obtain ⟨N,h,n⟩ := round_local T modl.one modl.inv (add_nonneg modl.nonneg nn) small id adj op app
  refine ⟨N,h,?_,n⟩
  intro x hx
  apply (opNorm_sub_le_add_sub _ (W*T x) _).trans
  rw [← Matrix.mul_sub]
  exact add_le_add (corner_error iso span _ (le x hx))
    ((opNorm_mul_le_right l _).trans (by rw [opNorm_sub_comm]; exact n x hx))

end BabaiDiameter.LogLog
