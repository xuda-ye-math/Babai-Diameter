import BabaiDiameter.LogLog.PackingReductionBounds

/-! A short table with small difference group admits a large subtable
whose differences generate a subgroup of uniformly bounded derived length. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Subgroup
open scoped Classical

theorem World.short_depth {s : Scales} (w : World s) {x : Stage s} {cut : Cutoff s.a.A s.P}
    {M : ℝ} (st : x.Stalled cut M) (big : s.bStar ≤ x.base)
    (T : Finset x.f.Q) (ne : T.Nonempty) (sub : T ⊆ x.balls.sets ((s.R:ℝ)^1))
    (small : Small s.B (closure (Depth.diff T:Set x.f.Q))) :
    ∃ E : Finset x.f.Q, E ⊆ T ∧ E.Nonempty ∧
      log (T.card:ℝ) ≤ 2*log (E.card:ℝ)+x.base/s.W^4 ∧
      Layers.term (closure (Depth.diff E:Set x.f.Q)) ⌈10^60*s.ℓ⌉₊ = ⊥ := by
  obtain ⟨localSub,short⟩ := PackingReduction.radii st sub
  let J := closure (Depth.diff T:Set x.f.Q)
  have ctl : Layers.Controlled x.f.V ((s.P:ℝ)^35) J :=
    ⟨(Depth.diff T:Set x.f.Q),rfl,Finset.coe_subset.mpr
      (short.trans (x.f.V.mono (pow_le_pow_right₀ s.P1 (by decide))))⟩
  obtain ⟨a⟩ := w.amplified x.f
  obtain ⟨R,normal,sol,_,vol⟩ := radical_size w.ready (w.data a) J small ctl
  obtain ⟨B,bt,bn,num,solB⟩ := PackingReduction.soluble ne rfl R
  obtain ⟨loss,room⟩ := PackingReduction.loss w.large big
  by_cases mass : x.base/s.W^5 ≤ log (B.card:ℝ)
  · obtain ⟨E,eb,en,keep,done⟩ := Depth.table_depth w x.f x.balls big (fun _ => st.later)
      B bn mass ((Depth.diff_mono bt).trans localSub)
      (fun _ h => short (Depth.diff_mono bt h)) solB
    have nn := log_nonneg (Nat.one_le_cast.mpr (Finset.card_pos.mpr bn) : 1 ≤ (B.card:ℝ))
    have wp := s.Wp
    have pos : 0 ≤ s.ℓ^10*s.W^2 := by positivity
    refine ⟨E,eb.trans bt,en,?_,done⟩
    linarith only [num,vol,loss,room,pos,PackingReduction.twice s nn keep]
  · obtain ⟨z,hz⟩ := ne
    refine ⟨{z},Finset.singleton_subset_iff.mpr hz,Finset.singleton_nonempty _,?_,?_⟩
    · rw [Finset.card_singleton,Nat.cast_one,log_one]
      linarith only [num,vol,loss,room,not_le.mp mass]
    · apply bot_unique
      apply (Layers.le _ _).trans
      apply (closure_le _).mpr
      intro y hy
      obtain ⟨u,hu,v,hv,rfl⟩ := Depth.mem_diff.mp hy
      rw [Finset.mem_singleton.mp hu,Finset.mem_singleton.mp hv,inv_mul_cancel]
      exact Subgroup.one_mem _

end BabaiDiameter.LogLog
