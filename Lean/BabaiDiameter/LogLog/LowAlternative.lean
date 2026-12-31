import BabaiDiameter.LogLog.LowTest

/-! A failed test produces a centralizer that can be charged at bounded cost. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

open Screen

def intersection {G : Type} [Group G] (V : BallSystem G) (t : ℝ) (z : G) :=
  (V.sets t).filter (fun g => Commute g z)

theorem Rates.intersect (r : Rates s) (w : World s) {x : Stage s} {cut : Cutoff s.a.A s.P}
    (ready : x.Ready cut) (V : BallSystem x.f.Q) {a : ℝ}
    (ap : 0 ≤ a) (fit : V.sets a ⊆ x.balls.sets s.R)
    {z : x.f.Q} (hz : z ∈ V.sets a) (nz : z ≠ 1)
    {d : ℝ} (dp : 0 < d) (ret : Retains s.B (intersection V a z) d)
    (pay : r.Paid w x z d) : r.Resolves w cut x := by
  have le := le_self_pow₀ s.R1 (by decide : 1201 ≠ 0)
  have sz := x.short cut ready (le.trans s.U_covers) (fit hz)
  have len := (Low.short_boundary s).trans (pow_le_pow_right₀ s.P1 (by decide : 35 ≤ 100))
  refine r.central_step w (T:=intersection V a z) ready (Finset.mem_filter.mpr ⟨V.one ap,Commute.one_left _⟩)
    ?_ nz (x.f.V.mono len sz) (fun _ h => (Finset.mem_filter.mp h).2)
    dp ret pay s.Rp le ((Finset.filter_subset _ _).trans fit)
  intro g hg
  obtain ⟨c,n⟩ := Finset.mem_filter.mp hg
  exact Finset.mem_filter.mpr ⟨V.inv c,n.inv_left⟩

namespace Low
variable {x : Stage s} {cut : Cutoff s.a.A s.P}
variable {w : World s} {r : Rates s} {M : ℝ}

theorem alternative (h : Low x) (p : Funds w r) (ready : x.Ready cut) :
    r.Resolves w cut x ∨ Nonempty (Success x) := by
  have u := narrow w
  obtain ⟨z⟩ := h.compression w u
  by_cases good : Trace.LocalTests (wordBalls x.A) Trace.tests (sampleBall s.J)
      (ball x.A (zone s.J))
  · exact Or.inr (h.test u z good)
  obtain ⟨l⟩ := u.base h z
  obtain ⟨y,hy,ny,large⟩ := failure x.A ⟨1,x.good.unit⟩ (u.ly1.trans u.fields)
    (zero_le_one.trans u.zp) good
  have fit : zone s.J + 2 ≤ (s.R:ℝ) := by linarith only [u.full,s.Rp]
  have dp : 0 < x.b/10 := div_pos h.bp (by norm_num)
  left
  refine r.intersect w ready (wordBalls x.A) (a:=zone s.J+2) l.ap.le
    ((ball_mono fit).trans (x.words s.Rp.le)) hy ny dp ?_ (r.plain_step w ?_)
  · intro E sub ne sm
    have bound := l.weak h p (sub.trans (Finset.filter_subset _ _)) ne sm
    change x.b ≤ 2*center (wordBalls x.A) (zone s.J+2) y + 1 at large
    change x.b/10 + log (E.card:ℝ) ≤ center (wordBalls x.A) (zone s.J+2) y
    linarith only [large,bound,h.big,u.land]

  · have le : x.b ≤ x.b/10*exp 10 := by
      linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 10) h.bp.le,h.bp]
    exact (fee_le h.bp dp (by norm_num) le).trans (by linarith only [r.high])

end Low
end BabaiDiameter.LogLog
