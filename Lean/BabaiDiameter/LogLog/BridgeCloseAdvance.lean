import BabaiDiameter.LogLog.BridgeCloseWidth

/-! Rich conjugacy records advance the centralizer tests by one pair of segments. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix Subgroup Layers Vtlean.NonVN
open scoped Classical

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

variable (a : Active x) (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
include w st

theorem rich {i : ℕ} (hi : i < a.N.m) (run : a.Runs i)
    {F : Finset x.f.Q} (ok : Allowed x (a.N.m-i) F) :
    ∀ D : Finset x.f.Q, D ⊆ ball (a.p.table i F 1) (s.W^5) → (D.card:ℝ) ≤ s.W^13 →
      ∃ V : Finset x.f.Q, V ⊆ ball (a.p.table i F 1) 6 ∧ quota x ≤ log (V.card:ℝ) ∧
        ∀ u ∈ V, ∀ g ∈ D, g*u*g⁻¹ ∈ a.p.table (i+1) F (4/5) := by
  obtain ⟨z,hz,Y,sub,ne,inj,orbit⟩ := a.recover_orbit w st hi.le run ok
  have gain := a.quota_loss w st (a.recover_size w st hi.le run ok) orbit
  intro D words size
  have k : a.N.m-i ≤ a.N.m+1 := by omega
  obtain ⟨V,hV,_,price,test⟩ := a.p.temporary (baseP st) (a.room w.large).1 i hi F D ok.one
    (a.allowed_motion w k ok) (a.allowed_size w k ok size)
    (words.trans (ball_mono (a.room w.large).2.2.1)) z hz Y sub ne inj
    (fun _ => a.word_entropy st hi.le ok.one sub)
  exact ⟨V,hV,gain.trans price,test⟩

theorem advance (big : s.bStar ≤ x.base) (deny : ¬ r.Resolves w cut x)
    {i : ℕ} (hi : i < a.N.m) (run : a.Runs i) : a.Runs (i+1) := by
  intro F ok
  rw [show a.N.m-(i+1)+1 = a.N.m-i by omega] at ok
  have test : Test x (a.p.table i F 1) := by
    have ok' := ok.shift (x.balls.one zero_le_one)
    have sub : a.p.table i (F ∪ F.image (fun v => v*1)) (4/5) ⊆ a.p.table i F 1 :=
      fun _ hu => (a.p.test_shift (baseP st) hi.le F 1
        (a.mem_at.mp (x.balls.one zero_le_one)) _ hu).1
    intro z hz cen
    apply run _ ok' z hz
    exact mem_centralizer_iff.mpr fun u hu => mem_centralizer_iff.mp cen u
      (residual_mono s.B (Subgroup.closure_mono (Finset.coe_subset.mpr sub)) hu)
  have fit := a.words_short w hi.le ok.one zero_le_one
  rcases w.advance x.f (a.p.table i F 1) (a.p.table (i+1) F (4/5))
      (a.p.table_one i F zero_le_one) (fun _ h => a.p.table_inv h)
      (a.p.table_one (i+1) F (by norm_num)) (fun _ h => a.p.table_inv h)
      (fit.trans (short_at st)) test (quota_large w big)
      (quota_limit (a.recover_size w st hi.le run ok)) (a.rich w st hi run ok) with
    next | ⟨g,h,p,up,down,cert,D,adm,keep,lift⟩
  · exact next
  · exact (deny (pay_table w r st p up down cert adm keep fit lift)).elim

end BabaiDiameter.LogLog.Bridge.Active
