import BabaiDiameter.LogLog.PowerRescale
import BabaiDiameter.LogLog.Retention

/-! A strict transition from a table inside a centralizer. Both
the cost calculation and the rescaling take place in the old frame. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

def fee (b d : ℝ) := 1 + max (log b - log d) 0

theorem fee_le {b d β : ℝ} (bp : 0 < b) (dp : 0 < d) (np : 0 ≤ β)
    (le : b ≤ d*exp β) : fee b d ≤ 1+β := by
  have t := log_le_log bp le
  rw [log_mul dp.ne' (exp_pos _).ne',log_exp] at t
  exact add_le_add_right (max_le (by linarith only [t]) np) _

namespace Rates
variable (r : Rates s) (w : World s) {x : Stage s}

def Paid (x : Stage s) (z : x.f.Q) (d : ℝ) :=
  ∀ (g : Frame s), g.H ≤ x.f.H →
    (∀ u : x.f.H, u.val ∈ g.H → Commute z (x.f.view.q u)) →
    ∀ c ≤ fee x.b d, r.bill w x.f g c

theorem plain_step {z : x.f.Q} {d : ℝ} (le : fee x.b d ≤ r.A) : r.Paid w x z d :=
  fun _ _ _ _ hc => r.small w (hc.trans le)

theorem power_step {z : x.f.Q} {a b H d : ℝ} {k : ℕ}
    (B : BallSystem x.f.Q) (ha : 0 ≤ a)
    (fit : (Powers.height k)^6*(10*k*a) ≤ b)
    (short : B.sets b ⊆ x.f.V.sets ((s.P:ℝ)^100))
    (base : H ≤ log ((B.sets a).card:ℝ))
    (top : log ((B.sets b).card:ℝ) ≤ H + H/1000)
    (thin : Screen.Thin B b (H/(r.d.K*Powers.height k)))
    (large : r.d.K*(Powers.height k)^2 ≤ H)
    (h : Powers.Size r k) (hz : z ∈ B.sets a) (ord : k ≤ orderOf z)
    (cost : fee x.b d ≤ r.A*log k) : r.Paid w x z d := by
  intro g sub comm c hc
  exact Or.inr (Or.inl (Powers.rescale w sub B ha fit short base top thin large h z hz ord
    comm (hc.trans cost)))

abbrev Resolves (cut : Cutoff s.a.A s.P) (x : Stage s) :=
  Bill.Resolve (r.bill w) cut s.count x

theorem central_step {cut : Cutoff s.a.A s.P} (ready : x.Ready cut)
    {T : Finset x.f.Q} (one : 1 ∈ T) (inv : ∀ y ∈ T, y⁻¹ ∈ T)
    {z : x.f.Q} (nz : z ≠ 1) (sz : z ∈ x.f.V.sets ((s.P:ℝ)^100))
    (comm : ∀ y ∈ T, Commute y z) {d : ℝ} (dp : 0 < d)
    (ret : Retains s.B T d) (pay : r.Paid w x z d)
    {t : ℝ} (tp : 0 < t) (tr : t ≤ (s.R:ℝ)^1201) (sub : T ⊆ x.balls.sets t) : r.Resolves w cut x := by
  obtain ⟨g,p,A,adm,lo,cover⟩ :=
    ret.descend dp one inv (sub.trans (x.short cut ready (tr.trans s.U_covers)))
  have cp : z ∈ centralizer (Subgroup.closure (T:Set x.f.Q) : Set x.f.Q) := by
    rw [centralizer_closure]
    exact mem_centralizer_iff.mpr fun y hy => (comm y hy).eq
  have central (u : x.f.H) (hu : u.val ∈ g.H) : Commute z (x.f.view.q u) :=
    (mem_centralizer_iff.mp cp _ ((p.full u).mpr hu)).symm
  have st := x.f.witness w.e w.ready.lifts (k:=x.f) le_rfl p.sub sz nz
    (fun u hu => central u (residual_le s.B _ hu))
  have lift : x.Liftable p.below x.v t A := by
    refine x.passage_lift x.v p ?_
    intro y hy
    obtain ⟨u,e,h⟩ := cover y hy
    exact ⟨u,e,sub h⟩
  let y := x.transfer p.below x.v tp adm lift
  have le : x.charge y ≤ fee x.b d :=
    add_le_add_right (max_le_max (sub_le_sub_left (log_le_log dp lo) x.b.log) le_rfl) _
  exact Bill.paid (y:=y) p.below
    ((x.transfer_static p.below tp adm cut lift).trans (x.stay cut)) (mul_le_mul_of_nonneg_left tr x.rp.le) st
    (pay g p.sub central _ le)

end Rates
end BabaiDiameter.LogLog
