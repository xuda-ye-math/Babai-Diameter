import BabaiDiameter.Motion.Rotation
import BabaiDiameter.Motion.Phase
import BabaiDiameter.Balance.Sample
import BabaiDiameter.Spectral.Intertwiner
import BabaiDiameter.Spectral.Rank

/-! A fixed spectral threshold on the unnormalized Gram matrix. Its
discarded part is small in Hilbert–Schmidt norm relative to the scale
of the sample. Only the model letters need a commutator estimate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Trace
open Matrix Real Finset Balance Motion
open scoped ComplexOrder

def tests : ℕ := 10^104
def gain : ℝ := 1/10^240
theorem count : (tests:ℝ) = 10^104 := by norm_num [tests]

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem interval (v : I → ℝ) {δ : ℝ} (pos : 0 < δ)
    (room : 3*δ*Fintype.card I ≤ 1) :
    ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ ∀ i, δ ≤ |v i - t| := by
  let tick (j : Fin (Fintype.card I + 1)) := 1+3*δ*j.val
  have h (j) : 1 ≤ tick j ∧ tick j ≤ 2 := by
    have le : ((j:Fin (Fintype.card I+1)).val:ℝ) ≤ Fintype.card I :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    unfold tick
    exact ⟨le_add_of_nonneg_right (by positivity),
      by linarith only [room,mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 3*δ)]⟩
  by_contra! bad
  choose f near using fun i => bad (tick i) (h i).1 (h i).2
  have diff (i j : Fin (Fintype.card I + 1)) (lt : (i.val:ℕ) < j.val) : f i ≠ f j := by
    intro e
    have l := (abs_lt.mp (near j)).1
    have r := (abs_lt.mp (near i)).2
    rw [e] at r
    have le : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast lt
    unfold tick at l r
    linarith only [l,r,pos,mul_le_mul_of_nonneg_left le pos.le]
  have inj : Function.Injective f := fun i j e => by
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact (diff _ _ a e).elim
    · exact Fin.ext a
    · exact (diff _ _ a e.symm).elim
  simpa using Fintype.card_le_of_injective f inj

variable {H A P : Matrix I I ℂ} {r t : ℝ}

theorem tail (pos : H.PosSemidef) (hi : t ≤ 2) :
    (H - spectralCut H t * H).frobeniusNorm^2 ≤ 2 * H.trace.re := by
  let p := pos.isHermitian
  have d := p.isDiagonalization
  have tr : H.trace.re = ∑ i, p.eigenvalues i := d.re_trace_eq
  rw [spectralCut,(d.sub ((d.cfc _).mul d)).frobeniusNorm_sq,tr,mul_sum]
  apply sum_le_sum
  intro i _
  have nn := d.posSemidef_iff.mp pos i
  unfold above
  split_ifs with k
  · simp only [one_mul,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact mul_nonneg (by norm_num) nn
  · rw [zero_mul,sub_zero,sq]
    exact mul_le_mul_of_nonneg_right ((le_of_not_gt k).trans hi) nn

theorem slow_phase (proj : IsStarProjection P) (u : A ∈ unitaryGroup I ℂ)
    (bad : (1 - gain) * P.rank ≤ ‖(P*A).trace‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ speed P A c ^ 2 ≤ 2*gain*P.rank := by
  obtain ⟨c,hc,eq⟩ := align (HS.pair (A*P) P)
  refine ⟨c,hc,?_⟩
  have d : HS.dot (A*P) (c • P) = ‖(P*A).trace‖ := by
    rw [HS.dot,HS.pair,Matrix.mul_smul,trace_smul,smul_eq_mul]
    change (c * HS.pair (A*P) P).re = _
    rw [eq,Complex.ofReal_re,HS.pair_swap,Complex.norm_conj,HS.pair,proj.conjTranspose_eq,
      ← Matrix.mul_assoc,trace_mul_comm _ P,← Matrix.mul_assoc,proj.mul_self]
  rw [speed,HS.sub_sq,HS.isometry u,frobeniusNorm_smul,hc,d,one_mul,projection_rank_sq proj]
  linarith only [bad]

theorem speed_compare (B C : Matrix I I ℂ) (u : A ∈ unitaryGroup I ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    speed B A c ≤ 2*(B-C).frobeniusNorm + speed C A c := by
  unfold speed
  apply (frobeniusNorm_sub_le_add_sub _ (A*C) _).trans
  rw [← Matrix.mul_sub,HS.isometry u]
  apply (add_le_add_right (frobeniusNorm_sub_le_add_sub _ (c • C) _) _).trans
  rw [← smul_sub,frobeniusNorm_smul,hc,frobeniusNorm_sub_comm C]
  exact le_of_eq (by ring)

omit [DecidableEq I] in
theorem speed_product (P H A : Matrix I I ℂ) (c : ℂ) :
    speed (P*H) A c ≤ speed P A c * H.opNorm := by
  unfold speed
  rw [← Matrix.mul_assoc,← Matrix.smul_mul,← Matrix.sub_mul]
  exact frobeniusNorm_mul_le_mul_opNorm _ _

theorem slow (B : Matrix I I ℂ) (pos : H.PosSemidef)
    (rp : 0 ≤ r) (tr : H.trace.re = tests*r^2)
    (op : H.opNorm ≤ 4*tests)
    (near : (B-H).frobeniusNorm ≤ tests*r/10^50)
    (lo : 1 ≤ t) (hi : t ≤ 2)
    (u : A ∈ unitaryGroup I ℂ)
    (bad : (1 - gain) * (spectralCut H t).rank ≤ ‖(spectralCut H t*A).trace‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ speed B A c ≤ 100*(tests*r/10^50) := by
  let P := spectralCut H t
  obtain ⟨c,hc,h⟩ := slow_phase (cut_projection pos.isHermitian t) u bad
  refine ⟨c,hc,?_⟩
  have rank : (P.rank:ℝ) ≤ tests*r^2 := by
    rw [← tr]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) lo).trans (cut_count pos t)
  have a : speed P A c ≤ r/10^66 := by
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    apply (mul_le_mul_of_nonneg_left rank (by unfold gain; positivity : 0 ≤ 2*gain)).trans
    rw [count,gain]
    linarith only [sq_nonneg r]
  have b : (H-P*H).frobeniusNorm ≤ 10^53*r := by
    refine le_of_sq_le_sq ((tail pos hi).trans ?_) (by positivity)
    rw [tr,count]
    linarith only [sq_nonneg r]
  have e := (speed_product P H A c).trans
    (mul_le_mul a op (opNorm_nonneg _) (by positivity))
  apply (speed_compare B (P*H) u hc).trans
  rw [count] at near e ⊢
  linarith only [near,e,b,rp,frobeniusNorm_sub_le_add_sub B H (P*H)]

end BabaiDiameter.LogLog.Trace
