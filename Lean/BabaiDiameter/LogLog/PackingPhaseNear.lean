import BabaiDiameter.LogLog.PackingPhaseGram

/-! Approximate eigenvectors obtained by moving a test through a short word. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.PhaseRows
open Matrix Real Finset HS
open scoped Classical commutatorElement ComplexOrder

def gap (k : ℝ) := 1/k^20
def noise (k : ℝ) := 1/k^100

theorem huge {k : ℝ} (big : 10^30 ≤ k) : 1000 ≤ k := le_trans (by norm_num) big

theorem base {k : ℝ} (big : 10^30 ≤ k) : 1 ≤ k := le_trans (by norm_num) (huge big)

theorem pos {k : ℝ} (big : 10^30 ≤ k) : 0 < k := zero_lt_one.trans_le (base big)

theorem gap_pos {k : ℝ} (big : 10^30 ≤ k) : 0 < gap k := by
  have := pos big
  unfold gap
  positivity

theorem gap_small {k : ℝ} (big : 10^30 ≤ k) : gap k ≤ 1/10 := by
  unfold gap
  exact one_div_le_one_div_of_le (by norm_num)
    ((le_trans (by norm_num) (huge big)).trans (le_self_pow₀ (base big) (by decide)))

theorem noise_pos {k : ℝ} (big : 10^30 ≤ k) : 0 < noise k := by
  have := pos big
  unfold noise
  positivity

set_option maxRecDepth 2048 in
theorem enough {k : ℝ} (big : 10^30 ≤ k) {n : ℝ} (le : n ≤ 10*k) :
    n*noise k ≤ (gap k)^2 := by
  have kp := pos big
  refine (mul_le_mul_of_nonneg_right le (noise_pos big).le).trans ?_
  unfold gap noise
  have e : 10 ≤ k^59 :=
    (le_trans (by norm_num) (huge big)).trans (le_self_pow₀ (base big) (by decide))
  field_simp
  linarith only [e]

structure Model {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    (U : G →* Matrix I I ℂ) (S Q : Matrix I I ℂ) (k : ℝ) : Prop where
  uni : ∀ x, U x ∈ unitaryGroup I ℂ
  big : 10^30 ≤ k
  psd : S.PosSemidef
  unit : S.frobeniusNorm = 1
  proj : IsStarProjection Q
  small : (Q.rank:ℝ) ≤ k^4
  leak : ((1-Q)*S).frobeniusNorm ≤ noise k

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {U : G →* Matrix I I ℂ} {S Q : Matrix I I ℂ} {k : ℝ} {a b : G} {z : ℂ}

def move (U : G →* Matrix I I ℂ) (S : Matrix I I ℂ) (a : G) : ℝ :=
  (U a*S-S*U a).frobeniusNorm

def twist (U : G →* Matrix I I ℂ) (S : Matrix I I ℂ) (a b : G) (z : ℂ) : ℝ :=
  (U a*(U b*S)-z • (U b*(U a*S))).frobeniusNorm

def Seen (U : G →* Matrix I I ℂ) (S : Matrix I I ℂ) (k : ℝ) (a b : G) (z : ℂ) : Prop :=
  ‖z‖ = 1 ∧ move U S b ≤ (gap k)^2 ∧ twist U S a b z ≤ (gap k)^2

namespace Model

theorem tiny (h : Model U S Q k) : noise k ≤ (gap k)^2 := by
  simpa only [one_mul] using enough h.big (n := 1) (by linarith only [base h.big])

theorem paid (h : Model U S Q k) : (Q.rank:ℝ)^2*(7*gap k) ≤ 1/2 := by
  have kp := pos h.big
  have gp := gap_pos h.big
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h.small 2) (by positivity : 0 ≤ 7*gap k)).trans ?_
  unfold gap
  have e : 14 ≤ k^12 :=
    (le_trans (by norm_num) (huge h.big)).trans (le_self_pow₀ (base h.big) (by decide))
  field_simp
  linarith only [e]

theorem compressed (h : Model U S Q k) (cheap : move U S a ≤ (gap k)^2) :
    (U a*S-Q*(U a*S)*Q).frobeniusNorm ≤ 3*(gap k)^2 := by
  have us := h.uni a
  have nq := h.proj.one_sub.opNorm_le_one
  have l₁ : ((1-Q)*(U a*S)).frobeniusNorm ≤ (gap k)^2 + (gap k)^2 := by
    rw [show (1-Q)*(U a*S) = (1-Q)*(U a*S-S*U a)+(1-Q)*S*U a by
      rw [Matrix.mul_sub,← Matrix.mul_assoc _ S,sub_add_cancel]]
    apply (frobeniusNorm_add_le _ _).trans
    rw [frobeniusNorm_mul_coisometry _ (show U a*(U a)ᴴ = 1 from us.2)]
    exact add_le_add ((contract nq _).trans cheap) (h.leak.trans h.tiny)
  have l₂ : (U a*S*(1-Q)).frobeniusNorm ≤ (gap k)^2 := by
    rw [Matrix.mul_assoc,isometry us,← frobeniusNorm_conjTranspose,conjTranspose_mul,
      h.psd.isHermitian.eq,h.proj.one_sub.isHermitian.eq]
    exact h.leak.trans h.tiny
  have l₃ := contract h.proj.opNorm_le_one (U a*S*(1-Q))
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub,← Matrix.mul_assoc Q _ Q] at l₃
  rw [Matrix.sub_mul,Matrix.one_mul] at l₁
  have l₂' : (Q*(U a*S)-Q*(U a*S)*Q).frobeniusNorm ≤ (gap k)^2 := by
    rw [Matrix.mul_sub,Matrix.mul_one] at l₂
    exact l₃.trans l₂
  exact (frobeniusNorm_sub_le_add_sub _ (Q*(U a*S)) _).trans
    ((add_le_add l₁ l₂').trans_eq (by ring))

private theorem error (h : Model U S Q k) (see : Seen U S k a b z) :
    (U a*S*U b-z • (U b*(U a*S))).frobeniusNorm ≤ 2*(gap k)^2 := by
  rw [two_mul]
  apply (frobeniusNorm_sub_le_add_sub _ (U a*(U b*S)) _).trans
  refine add_le_add ?_ see.2.2
  rw [Matrix.mul_assoc,← Matrix.mul_sub,isometry (h.uni a),frobeniusNorm_sub_comm]
  exact see.2.1

theorem off {c : G} {y : ℂ} (h : Model U S Q k) (u : Seen U S k a b z)
    (v : Seen U S k c b y) (sep : gap k ≤ ‖z-y‖) :
    ‖pair (U a*S) (U c*S)‖ ≤ 4*gap k := by
  have hb := h.uni b
  have f := pair_delta (A:=U a*S*U b) (B:=U c*S*U b)
    (C:=z • (U b*(U a*S))) (D:=y • (U b*(U c*S)))
  rw [Phases.right_cancel hb,Phases.phase_pair,pair_cancel hb,Phases.phase_norm u.1,
    frobeniusNorm_mul_coisometry _ (show U b*(U b)ᴴ = 1 from hb.2),
    isometry (h.uni c),frobeniusNorm_smul,u.1,isometry hb,isometry (h.uni a),
    h.unit,mul_one,one_mul,one_mul] at f
  apply le_of_mul_le_mul_left _ (gap_pos h.big)
  exact (mul_le_mul_of_nonneg_right sep (norm_nonneg _)).trans
    (f.trans ((add_le_add (h.error u) (h.error v)).trans_eq (by ring)))

theorem count {X : Type} [Fintype X] (h : Model U S Q k) (a : X → G)
    (cheap : ∀ i, move U S (a i) ≤ (gap k)^2)
    (apart : ∀ i j, i ≠ j → ∃ b z y, Seen U S k (a i) b z ∧
      Seen U S k (a j) b y ∧ gap k ≤ ‖z-y‖) : Fintype.card X ≤ Q.rank^2 := by
  refine gram h.proj (gap_pos h.big).le (gap_small h.big) h.paid (fun i => U (a i)*S)
    (fun i => (isometry (h.uni _) _).trans h.unit) (fun i => h.compressed (cheap i)) ?_
  intro i j ne
  obtain ⟨_,_,_,u,v,sep⟩ := apart i j ne
  exact h.off u v sep

end Model

end BabaiDiameter.LogLog.Packing.PhaseRows
