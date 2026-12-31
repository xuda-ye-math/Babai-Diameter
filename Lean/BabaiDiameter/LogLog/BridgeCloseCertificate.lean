import BabaiDiameter.LogLog.BridgeCloseBudget

/-! The common charge for one or two inverse images, and the disjoint case. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix Subgroup Layers Vtlean.NonVN
open scoped Classical

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

variable (w : World s) (r : Rates s) (st : x.Stalled cut s.count)

include st

theorem pay_lift {g h : BabaiDiameter.LogLog.Frame s}
    (below : h.Below x.f) (up : g.H ≤ x.f.H) (down : h.H ≤ g.H)
    (cert : Certificate g h) {D : Finset h.Q} (adm : Admissible D)
    (size : quota x/s.count ≤ log (D.card:ℝ))
    {t : ℝ} (tp : 0 < t) (tr : t ≤ (s.R:ℝ)^1201)
    (lift : x.Liftable below x.v t D) : r.Resolves w cut x := by
  let y := x.transfer below x.v tp adm lift
  have retain : x.b/(4*(s.count:ℝ)^3) ≤ y.b := quota_retain.trans size
  obtain ⟨strict,cost⟩ := w.cert_step (s.Jp.trans_le st.big) retain up down cert
  exact Bill.paid (y := y) below
    ((x.transfer_static below tp adm cut lift).trans (x.stay cut))
    (mul_le_mul_of_nonneg_left tr x.rp.le) strict (r.certified w cost)

theorem pay_table {g h : BabaiDiameter.LogLog.Frame s}
    (below : h.Below x.f) (up : g.H ≤ x.f.H) (down : h.H ≤ g.H)
    (cert : Certificate g h) {D : Finset h.Q} (adm : Admissible D)
    (size : quota x/s.count ≤ log (D.card:ℝ)) {A : Finset x.f.Q}
    (fit : A ⊆ x.balls.sets ((s.R:ℝ)^1200))
    (words : ∀ z ∈ D, ∃ u : h.H, h.view.q u = z ∧ ∃ v : x.f.H, u.val = v.val ∧
      x.f.view.q v ∈ A) : r.Resolves w cut x := by
  apply pay_lift w r st below up down cert adm size (pow_pos s.Rp _) le_rfl
  intro z hz
  obtain ⟨u,eq,v,e,hv⟩ := words z hz
  refine ⟨u,eq,?_⟩
  rw [show inclusion below.sub u = v from Subtype.ext e]
  exact (mem_motion.mp (fit hv)).trans (pow_le_pow_right₀ s.R1 (by decide))

theorem not_disjoint (deny : ¬ r.Resolves w cut x) {a b : x.f.Q}
    (ha : a ∈ x.balls.sets ((s.R:ℝ)^1200)) (hb : b ∈ x.f.V.sets ((s.P:ℝ)^6))
    (na : a ≠ 1) (nb : b ≠ 1) : ¬ ∀ g : x.f.Q, Commute (g*a*g⁻¹) b := by
  intro comm
  obtain ⟨L,h,p,D,adm,keep,lift,cert⟩ :=
    w.one x.f (x.balls.sets 1) (x.table le_rfl) ((starts x).trans (short_six st))
      a b (short_six st ha) hb na nb comm x.balls zero_le_one (pow_nonneg s.Rp.le _)
      (Finset.Subset.refl _) ha (room_one w) (x.short cut st.ready s.U_covers)
  exact deny (pay_lift w r st p.below le_rfl p.sub (certificate_pass p cert)
    adm ((quota_start st).trans keep) (pow_pos s.Rp _) le_rfl (x.passage_lift x.v p lift))

end BabaiDiameter.LogLog.Bridge.Active
