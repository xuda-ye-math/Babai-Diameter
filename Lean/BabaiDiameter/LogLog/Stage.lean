import BabaiDiameter.LogLog.Width
import BabaiDiameter.LogLog.Steps

/-! Concrete states with a normalized displacement ball. Permission to
use a ball is a separate condition checked only on outgoing steps. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Matrix Subgroup
open scoped Classical

structure Stage (s : Scales) where
  f : Frame s
  p : f.I → ℝ
  r : ℝ
  rp : 0 < r
  A : Finset f.Q
  good : Admissible A
  move : ∀ x ∈ A, motion (f.view.action x) p ≤ r

namespace Stage

variable {s : Scales} (x : Stage s) (cut : Cutoff s.a.A s.P)

def v := x.r⁻¹ • x.p

abbrev balls := motionBalls x.f.view.action x.v

def b := log (x.A.card : ℝ)

def δ := l2Norm (x.p - fibre x.f.view.label cut.v)

def read : Reading where
  r := x.r
  b := x.b
  w := max (x.f.w:ℝ) 1
  δ := x.δ cut
  rp := x.rp
  blo := table_lower x.good
  wlo := le_max_right ..
  δlo := l2Norm_nonneg _

abbrev Ready := (x.read cut).Ready s.U s.P

def first : Stage s where
  f := Frame.start s
  p := fibre (View.original s.a.G).label cut.v
  r := 1
  rp := zero_lt_one
  A := s.a.A
  good := s.a.good
  move := fun g hg =>
    ((View.original s.a.G).initial_motion ⟨g,trivial⟩ cut.v).trans (cut.move _ hg)

theorem first_δ : (first cut).δ cut = 0 := by
  rw [δ,l2Norm_eq_zero]
  exact sub_self _

theorem read_size : (x.read cut).b ≤ s.a.X :=
  (table_upper x.good x.f.order).trans s.a.card_le

theorem mem {g : x.f.Q} {t : ℝ} :
    g ∈ x.balls.sets t ↔ motion (x.f.view.action g) x.p ≤ x.r*t := by
  rw [balls,mem_motion,v,motion.smul,abs_of_pos (inv_pos.mpr x.rp),inv_mul_le_iff₀ x.rp]

theorem unit : x.A ⊆ x.balls.sets 1 := by
  intro g hg
  rw [x.mem,mul_one]
  exact x.move _ hg

theorem words {t : ℝ} (ht : 0 ≤ t) : Vtlean.NonVN.ball x.A t ⊆ x.balls.sets t := by
  simpa only [mul_one] using x.balls.words zero_le_one ht x.unit

theorem short (ready : x.Ready cut) {t : ℝ} (h : t ≤ s.U) :
    x.balls.sets t ⊆ x.f.V.sets s.short := by
  intro g hg
  apply x.f.view.recover cut (by linarith [s.P_large])
  exact (add_le_add_left ((x.mem.mp hg).trans (mul_le_mul_of_nonneg_left h x.rp.le)) _).trans
    (Reading.Ready.query _ ready)

theorem floor (ready : x.Ready cut) (exclude : ¬ ∀ g, g ∈ x.f.V.sets s.short) :
    -(s.a.X:ℝ) ≤ log x.r := by
  apply (neg_le_neg s.a.card_le).trans
  apply table_recovery (motionBalls x.f.view.action x.p) x.f.V (x.read cut) x.good _
    x.f.order ready _ exclude
  · exact fun g hg => mem_motion.mpr (x.move _ hg)
  · intro g hg e
    apply x.f.view.recover cut (by linarith [s.P_large])
    exact (add_le_add_left (mem_motion.mp hg) _).trans e

end Stage
end BabaiDiameter.LogLog
