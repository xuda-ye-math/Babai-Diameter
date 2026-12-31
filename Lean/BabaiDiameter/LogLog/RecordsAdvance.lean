import BabaiDiameter.LogLog.RecordsAdvanceCertificate
import BabaiDiameter.LogLog.RecordsAdvancePass

/-! Advance the centralizer test to a rich table, or produce an ordered
certificate together with a large projected table of short words. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical

theorem World.advance {s : Scales} (w : World s) (f : Frame s) (A E : Finset f.Q)
    (unit : 1 ∈ A) (symm : ∀ u ∈ A, u⁻¹ ∈ A)
    (e1 : 1 ∈ E) (es : ∀ u ∈ E, u⁻¹ ∈ E)
    (fit : ball A (8*s.W^5) ⊆ f.V.sets s.short)
    (test : ∀ z ∈ f.V.sets ((s.P:ℝ)^6),
      z ∈ centralizer (residual s.B (closure (A:Set f.Q)) : Set f.Q) → z = 1)
    {σ : ℝ} (big : s.W^6 ≤ σ) (size : σ ≤ log (A.card:ℝ)/(2*s.count:ℝ))
    (rich : ∀ D : Finset f.Q, D ⊆ ball A (s.W^5) → (D.card:ℝ) ≤ s.W^13 →
      ∃ V : Finset f.Q, V ⊆ ball A 6 ∧ σ ≤ log (V.card:ℝ) ∧
        ∀ u ∈ V, ∀ g ∈ D, g*u*g⁻¹ ∈ E) :
    (∀ z ∈ f.V.sets ((s.P:ℝ)^6),
      z ∈ centralizer (residual s.B (closure (E:Set f.Q)) : Set f.Q) → z = 1) ∨
    ∃ (g h : Frame s) (_ : h.Below f), g.H ≤ f.H ∧ h.H ≤ g.H ∧ Certificate g h ∧
      ∃ D : Finset h.Q, Admissible D ∧ σ/(s.count:ℝ) ≤ log (D.card:ℝ) ∧
        (∀ z ∈ D, ∃ u : h.H, h.view.q u = z ∧ ∃ v : f.H, u.val = v.val ∧
          f.view.q v ∈ ball A (8*s.W^5)) := by
  by_cases done : ∀ z ∈ f.V.sets ((s.P:ℝ)^6),
      z ∈ centralizer (residual s.B (closure (E:Set f.Q)) : Set f.Q) → z = 1
  · exact Or.inl done
  right
  push Not at done
  obtain ⟨z,sz,cen,nz⟩ := done
  have sp : 0 < σ := (pow_pos s.Wp 6).trans_le big
  have cp : 0 < (s.count:ℝ) := Nat.cast_pos.mpr s.count_pos
  have al := (subset_ball (one_le_two.trans (Internal.two s)) (S:=A)).trans fit
  by_cases nodis : ∀ x ∈ ball A (4*(s.count:ℝ)+12), x ≠ 1 →
      ∀ y ∈ closure (A:Set f.Q), y ≠ 1 → y ∈ f.V.sets ((s.P:ℝ)^6) →
        ¬∀ g ∈ closure (A:Set f.Q), Commute (g*x*g⁻¹) y
  · have active : z ∉ centralizer (residual s.B (closure (A:Set f.Q)) : Set f.Q) :=
      fun h => nz (test z sz h)
    obtain ⟨F,_,sub,num,non⟩ := w.external_test A unit symm rfl
      (al.trans (f.V.mono s.short_le_six)) z sz active
    have d : Records.Data s f s.count A (Records.slice A E F) σ :=
      ⟨w.large,s.count_pos,s.count_le,w.chains,al,Records.slice_sub,nodis,
        Records.slide w sub num rich⟩
    obtain ⟨h,p,D,adm,keep,words⟩ := d.descend w fit (Records.slice_unit e1)
      (Records.slice_symm es) big
    exact ⟨f,h,p.below,le_rfl,p.sub,Records.slice_certificate fit sz cen sub non p,
      D,adm,keep,words⟩
  · push Not at nodis
    obtain ⟨x,hx,nx,y,hy,ny,sy,comm⟩ := nodis
    have ap : 0 < log (A.card:ℝ) :=
      (mul_pos sp (by positivity : 0 < 2*(s.count:ℝ))).trans_le
        ((le_div_iff₀ (by positivity)).mp size)
    obtain ⟨g,p,L,h,q,D,adm,keep,words,cert⟩ :=
      internal s.count_pos s.count_le w.large w.one f A unit symm ap fit rfl test
        x y hx hy sy nx ny comm
    exact ⟨g,h,q.below.trans p.below,p.sub,q.sub,certificate_pass q cert,D,adm,
      (div_le_self sp.le (Nat.one_le_cast.mpr s.count_pos)).trans (size.trans keep),words⟩

end BabaiDiameter.LogLog
