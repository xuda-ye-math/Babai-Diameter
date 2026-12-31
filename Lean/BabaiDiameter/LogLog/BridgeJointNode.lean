import BabaiDiameter.LogLog.BridgeJointLeaves

/-! Join consecutive blocks by one nontrivial commutator. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Joint
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}
variable (p : Road N U v f)

structure Bound (k i : ℕ) (g : G) : Prop where
  ne : g ≠ 1
  move : ‖U g v-v‖ ≤ mass k*N.R^(1/8:ℝ)
  error : ∀ b, i ≤ b → b < i+2^k → b < 2*N.m → p.err b g ≤ mass k*(√f/N.R^90)

theorem join (hit : Hit N U v) {k i : ℕ} (hk : k+1 ≤ height N) {a c : G}
    (l : Bound p k i a) (r : Bound p k (i+2^k) c) :
    ∃ g, Bound p (k+1) i g := by
  have t := move_bound N (show k ≤ height N by omega)
  have as := l.move.trans t
  have cs := r.move.trans t
  obtain ⟨u,hu,nc⟩ := hit a c l.ne r.ne as cs
  let a' := u*a*u⁻¹
  have e : ‖U u v-v‖ ≤ mass k*N.R^(1/8:ℝ) :=
    (hu.trans (growth_base N)).trans (le_mul_of_one_le_left (rpow_nonneg N.Rp.le _) (mass_one k))
  have pos := mul_nonneg (zero_le_one.trans (mass_one k))
    (rpow_nonneg N.Rp.le (1/8:ℝ))
  have small : ‖U a' v-v‖ ≤ 3*(mass k*N.R^(1/8:ℝ)) := by
    apply (norm_conj U v u a).trans
    linarith only [l.move,e]
  have ok : ‖U a' v-v‖ ≤ N.R := by
    apply le_trans _ (move_bound N hk)
    rw [mass_next]
    linarith only [small,pos]
  refine ⟨bracket a' c,bracket_ne nc,?_,?_⟩
  · apply (norm_bracket U v a' c).trans
    rw [mass_next]
    linarith only [small,r.move]
  · intro b ib bi hb
    rw [mass_next]
    have price : √f/N.R^250 ≤ mass k*(√f/N.R^90) :=
      (N.room_mono (by decide : 90 ≤ 250) (sqrt_nonneg _)).trans
        (le_mul_of_one_le_left (div_nonneg (sqrt_nonneg _) (pow_nonneg N.Rp.le _)) (mass_one k))
    rcases lt_or_ge b (i+2^k) with bl|br
    · have left := l.error b ib bl hb
      have le : p.err b a' ≤ p.err b a+2*(√f/N.R^250) :=
        p.err_initial_conj b hb u a (hu.trans (Strip.lip_one N))
      apply (p.err_bracket b hb a' c cs).trans
      linarith only [left,le,price]
    · rw [pow_succ] at bi
      have right := r.error b br (by omega) hb
      apply (p.err_bracket_right b hb a' c ok).trans
      linarith only [right,price,div_nonneg (sqrt_nonneg f) (pow_nonneg N.Rp.le 250)]

end Joint

end BabaiDiameter.LogLog.Bridge.Road
