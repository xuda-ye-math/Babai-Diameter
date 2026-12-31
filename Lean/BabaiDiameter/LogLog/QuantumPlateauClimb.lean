import BabaiDiameter.LogLog.QuantumPlateauFamily

/-! Every failed commutator test gives a strictly better midpoint. The
rank bound prevents J such improvements, so no maximizer or compactness
assumption is needed. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Plateau

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]

variable {V : BallSystem G} {U : G →* Matrix ι ι ℂ} {E σ : Matrix ι ι ℂ}
  {d L a ε δ : ℝ} {n J : ℕ} {F : G → Matrix ι ι ℂ}

theorem start (uni : ∀ x, U x ∈ unitaryGroup ι ℂ) (proj : IsStarProjection E)
    (st : State σ) (supp : E*σ = σ) (dp : 1 ≤ d) (density : d*σ.opNorm ≤ L) (ap : 0 < a)
    (leak : ∀ x ∈ V.sets (J*a), ((1-E)*U x*σ.sqrt).frobeniusNorm ≤ ε)
    (small : ∀ x ∈ V.sets ((2*J+1)*a), x ≠ 1 → ‖trace (σ*U x)‖ ≤ δ) :
    ∃ F : G → Matrix ι ι ℂ, Family V U E d L a ε δ J F ∧ F 1 = σ := by
  let T (x : G) := U x * σ * (U x)ᴴ
  let F (x : G) := fill E σ (T x)
  have close (x) (hx : x ∈ V.sets (J*a)) : (F x-T x).traceNorm ≤ 4*ε :=
    translate_close proj st (uni x) (leak x hx)
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro g hg
    have sm : State (T g) := st.conj (uni g)
    refine ⟨fill_state proj st sm,fill_support proj supp _,?_,
      coefficient uni ap small hg (close _ hg)⟩
    have op : (T g).opNorm = σ.opNorm :=
      opNorm_isometry_conj (V:=U g) (mem_unitaryGroup_iff'.mp (uni g)) σ
    exact (mul_le_mul_of_nonneg_left (fill_norm proj sm op) (zero_le_one.trans dp)).trans
      (by linarith only [density])
  · intro x _ g hg hxg
    have eq : T (x*g) = U x*T g*(U x)ᴴ := by
      simp only [T,map_mul,conjTranspose_mul,Matrix.mul_assoc]
    apply (traceNorm_sub_le_add_sub _ (T (x*g)) _).trans
    have h := (distance_conj (uni x) (T g) (F g)).trans
      ((traceNorm_sub_comm (T g) (F g)).trans_le (close _ hg))
    rw [← eq] at h
    linarith only [h,close _ hxg]
  · unfold F T
    rw [map_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,fill_initial proj st supp]

theorem seek (uni : ∀ x, U x ∈ unitaryGroup ι ℂ) (proj : IsStarProjection E)
    (rank : (E.rank:ℝ) ≤ d) (dp : 1 ≤ d) (lp : 1 ≤ L) (ap : 0 < a)
    (ep : 0 < ε) (es : ε ≤ 1/32)
    {c : ℝ} (budget : ε*log (2*L/ε) ≤ c)
    (h : Family V U E d L a ε δ n F) (high : log d < entropy (F 1) + n*c) :
    ∃ ρ : Matrix ι ι ℂ, Feasible V U E d L a ε δ ρ ∧
      ∀ x ∈ V.sets a, (ρ.sqrt*U x-U x*ρ.sqrt).frobeniusNorm^2 ≤ 1000*c := by
  have t := scale lp ep es
  have cp : 0 ≤ c := (mul_nonneg ep.le (zero_le_one.trans t)).trans budget
  induction n generalizing F with
  | zero =>
    have atOne := h.point 1 (V.one (by positivity))
    rw [Nat.cast_zero,zero_mul,add_zero] at high
    exact (high.not_ge (upper atOne.state proj atOne.supp rank)).elim
  | succ n ih =>
    have one : 1 ∈ V.sets (((n+1:ℕ):ℝ)*a) := V.one (by positivity)
    have head := h.point 1 one
    by_cases ok : ∀ x ∈ V.sets a,
        ((F 1).sqrt*U x-U x*(F 1).sqrt).frobeniusNorm^2 ≤ 1000*c
    · exact ⟨F 1,head,ok⟩
    push Not at ok
    obtain ⟨x,hx,fail⟩ := ok
    have big := V.mono (le_mul_of_one_le_left ap.le
      (Nat.one_le_cast.mpr (Nat.succ_pos n))) hx
    have next := h.point _ big
    have near := h.link _ hx _ one (by rw [mul_one]; exact big)
    rw [mul_one] at near
    have increase := gain head.state next.state (uni x) head.supp next.supp rank dp lp
      head.cap next.cap ep es near
    apply ih (h.step dp ap hx)
    rw [one_mul]
    rw [Nat.cast_succ] at high
    linarith only [high,fail,increase,budget,cp]

end Plateau
end BabaiDiameter.LogLog.Quantum
