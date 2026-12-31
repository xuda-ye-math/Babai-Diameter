import BabaiDiameter.LogLog.View

/-! Projection to a coarser kernel and short representatives. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.View
open Subgroup Function Matrix Vtlean.NonVN
open scoped Classical
variable {G Q Q' : Type*} [Group G] [Group Q] [Group Q']
variable (a : View G Q) (b : View G Q') (le : a.N ≤ b.N)

def project (_le : a.N ≤ b.N) (i : a.I) : b.I :=
  b.label (surjInv a.all_labels i)

include le in
theorem project_label (x : G) : a.project b le (a.label x) = b.label x :=
  (b.same _ _).mpr (le ((a.same _ _).mp (rightInverse_surjInv a.all_labels _)))

include le in
theorem intertwine (g : a.H) (h : b.H) (eq : (g:G) = (h:G)) (i : a.I) :
    a.project b le (a.action (a.q g) i) = b.action (b.q h) (a.project b le i) := by
  obtain ⟨x,rfl⟩ := a.all_labels i
  rw [action_label,project_label,project_label,action_label,eq]

variable [Fintype G]

include le in
theorem lower_motion (g : a.H) (h : b.H) (eq : (g:G) = (h:G)) (w : a.I → ℝ) :
    motion (b.action (b.q h)) (fibre (a.project b le) w) ≤ motion (a.action (a.q g)) w :=
  motion.project _ w _ _ (a.intertwine b le g h eq)

include le in
theorem lower_distance (v : G → ℝ) (p : a.I → ℝ) :
    l2Norm (fibre (a.project b le) p - fibre b.label v) ≤ l2Norm (p - fibre a.label v) := by
  have h := fibre.contract (a.project b le) p (fibre a.label v)
  rw [fibre.comp,show a.project b le ∘ a.label = b.label from funext (a.project_label b le)] at h
  exact h

include le in
theorem transfer {r : ℝ} (rp : 0 < r) (v : G → ℝ) (p w : a.I → ℝ) :
    l2Norm (fibre (a.project b le) (r • w) - fibre b.label v) ≤
      l2Norm (p - fibre a.label v) + r * l2Norm (w - r⁻¹ • p) := by
  apply (a.lower_distance b le v _).trans
  apply (l2Norm_sub_le_add_sub _ p _).trans
  rw [add_comm]
  apply add_le_add_right
  have h := l2Norm_real_smul r (w - r⁻¹ • p)
  rw [smul_sub,smul_inv_smul₀ rp.ne',abs_of_pos rp] at h
  exact h.le

theorem initial_motion (g : a.H) (v : G → ℝ) :
    motion (a.action (a.q g)) (fibre a.label v) ≤ displacement v g.val :=
  (motion.project (Equiv.mulLeft g.val) v a.label _ (fun i => (a.action_label g i).symm)).trans_eq
    (motion_left g.val v)

variable {A : Finset G} {P : ℝ}

theorem recover (cut : Cutoff A P) (large : 1 < P) (p : a.I → ℝ) (t : Q)
    (h : motion (a.action t) p + 2 * l2Norm (p - fibre a.label cut.v) ≤ P^2) :
    t ∈ (a.balls (wordBalls A)).sets (2*P^5) := by
  have PP : P^2 < P^3 := pow_lt_pow_right₀ large (by decide)
  have k := (motion.move (a.action t) p (fibre a.label cut.v)).trans h
  have overlap := motion.overlap _ _ (k.trans_lt (PP.trans_le
    (cut.norm.trans_eq (fibre.norm a.label cut.v).symm)))
  obtain ⟨i,hi,hj⟩ := overlap
  obtain ⟨x,hx,nx⟩ := fibre.support _ _ hi
  obtain ⟨y,hy,ny⟩ := fibre.support _ _ hj
  obtain ⟨g,hg,gt⟩ := a.key (t:=t) (x:=x) (y:=y) (by rw [hx,hy])
  have xp : x ∈ ball A (P^5) := by_contra fun hn => nx (cut.supp x hn)
  have yp : y ∈ ball A (P^5) := by_contra fun hn => ny (cut.supp y hn)
  apply (a.mem_balls).mpr
  refine ⟨g,?_,gt⟩
  rw [hg,two_mul]
  have pp : 0 ≤ P^5 := pow_nonneg (zero_le_one.trans large.le) _
  exact mem_ball_mul pp pp yp (mem_ball_inv xp)

end BabaiDiameter.LogLog.View
