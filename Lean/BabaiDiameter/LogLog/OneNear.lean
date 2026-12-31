import BabaiDiameter.LogLog.OneNearTable

/-! The one-near transition retains a large set modulo every small
normal subgroup and provides a short centralizing subgroup outside the class. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

variable {s : Scales} {e : Estimates}

theorem one_near (ready : Exclude.Ready e s) (large : 10^600 ≤ s.q) (f : Frame s)
    {I : Type} [Fintype I] [DecidableEq I] {M : f.Q → Matrix I I ℂ}
    (data : Exclude.Data s f.V M)
    (ex : ∀ J : Subgroup f.Q, J.Normal →
      ((Small s.B J ∧ Controlled f.V ((s.P:ℝ)^30) J) ∨
        (∀ x ∈ J, x ∈ f.V.sets ((s.P:ℝ)^30))) → J = ⊥)
    {m : ℕ} (mp : 1 ≤ m) (ml : (m:ℝ) ≤ 10^501*s.W)
    (orb : ∀ (S : Finset f.Q) (x : f.Q), S ⊆ f.V.sets ((s.P:ℝ)^60) → x ∈ f.V.sets ((s.P:ℝ)^60) →
      ∃ F : Finset f.Q, F ⊆ ball S (m:ℝ) ∧ F.card < m ∧
        ∀ y ∈ f.V.sets ((s.P:ℝ)^60), (∀ g ∈ F, Commute y (g*x*g⁻¹)) →
          ∀ g ∈ Subgroup.closure (S:Set f.Q), Commute y (g*x*g⁻¹))
    (A : Finset f.Q) (adm : Admissible A) (al : A ⊆ f.V.sets ((s.P:ℝ)^6))
    (x y : f.Q)
    (sx : x ∈ f.V.sets ((s.P:ℝ)^6)) (sy : y ∈ f.V.sets ((s.P:ℝ)^6)) (nx : x ≠ 1) (ny : y ≠ 1)
    (comm : ∀ g : f.Q, Commute (g*x*g⁻¹) y) :
    ∃ T B : Finset f.Q, 1 ∈ T ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧ B ⊆ T ∧
      log (A.card:ℝ)/(2*m:ℝ) ≤ log (B.card:ℝ) ∧
      (∀ (V : BallSystem f.Q) (a b : ℝ), 0 ≤ a → 0 ≤ b → A ⊆ V.sets a → x ∈ V.sets b →
        T ⊆ V.sets (b+(2*(m:ℝ)+2+4*s.W^5)*a)) ∧
      (let L := Subgroup.closure (T:Set f.Q)
       (∀ N : Subgroup f.Q, N ≤ L → L ≤ Subgroup.normalizer (N:Set f.Q) → Small s.B N →
          ∀ u ∈ B, ∀ v ∈ B, u⁻¹*v ∈ N → u = v) ∧
       ∃ K : Subgroup f.Q, ¬ Small s.B K ∧ Controlled f.V ((s.P:ℝ)^9) K ∧
         K ≤ centralizer (L:Set f.Q)) := by
  obtain ⟨B,z,nz,sz,big,near,c⟩ := OneNear.choice mp orb adm al sx sy nx ny comm
  obtain ⟨T,unit,sym,sub,len,cen,test⟩ := OneNear.table s.W s.Wp.le near c
  have room := f.V.mono (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 10))
  refine ⟨T,B,unit,sym,sub,big,len,?_,?_⟩
  · intro N le norm sm u hu v hv hw
    have inB := near f.V _ _ (by positivity) (by positivity) al sx
    have sw := f.V.mono (OneNear.size large ml)
      (f.V.diff (by positivity) (by positivity) (inB hu) (inB hv))
    exact inv_mul_eq_one.mp (kernel_test ready large f data ex mp ml orb A adm
      (al.trans room) _ N le norm sm hw sw (test u hu v hv))
  obtain ⟨F,short,_,bad⟩ := sparse ready large f data ex mp ml orb A adm (al.trans room)
    z nz (room sz)
  exact ⟨Sparse.span z F,bad,OneNear.certificate al sz short,OneNear.central_span cen⟩

end BabaiDiameter.LogLog
