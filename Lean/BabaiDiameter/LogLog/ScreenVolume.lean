import BabaiDiameter.Testing.Scale
import BabaiDiameter.Conjugacy.Fibers
import BabaiDiameter.Foundations.Balls

/-! Volume bounds for the kernel, before any centralizer is tested. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen
open BabaiDiameter.Testing (Scale)
open Real Finset Conjugacy
variable {G : Type*} [Group G] {V : BallSystem G} {s : Scale} {R : ℝ}

structure Volume (V : BallSystem G) (s : Scale) (R : ℝ) : Prop where
  base : ((V.sets 1).card:ℝ) = exp s.h
  top : ((V.sets R).card:ℝ) ≤ s.size

namespace Volume
variable (h : Volume V s R)
include h

theorem card {r : ℝ} (hr : r ≤ R) : ((V.sets r).card:ℝ) ≤ s.size :=
  le_trans (Nat.cast_le.mpr (card_le_card (V.mono hr))) h.top

theorem low {r : ℝ} (hr : 1 ≤ r) : exp s.h ≤ ((V.sets r).card:ℝ) :=
  h.base ▸ Nat.cast_le.mpr (card_le_card (V.mono hr))

theorem log_high {r : ℝ} (rp : 0 ≤ r) (hr : r ≤ R) :
    log ((V.sets r).card:ℝ) ≤ s.h+s.h/1000 :=
  (log_le_log (Nat.cast_pos.mpr (V.positive rp)) (h.card hr)).trans_eq (log_exp _)

theorem log_low {r : ℝ} (hr : 1 ≤ r) : s.h ≤ log ((V.sets r).card:ℝ) :=
  (log_exp _).symm.trans_le (log_le_log (exp_pos _) (h.low hr))

theorem unif {r : ℝ} (hr : 1 ≤ r) (a : (V.sets r).Nonempty) :
    Diffuse (unifOn (V.sets r) a) (exp (-s.h)) := by
  apply (Diffuse.unif a).mono
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) (h.low hr)

end Volume

structure Radii (V : BallSystem G) (s : Scale) (R : ℝ) extends Volume V s R where
  b : ℝ
  r : ℝ
  start : 1 ≤ b
  order : b ≤ r
  room : 100*r ≤ R
  first : ((V.sets (b+2)).card:ℝ) ≤ s.τ*(V.sets b).card
  second : ((V.sets (r+b)).card:ℝ) ≤ s.τ*(V.sets r).card

end BabaiDiameter.LogLog.Screen
