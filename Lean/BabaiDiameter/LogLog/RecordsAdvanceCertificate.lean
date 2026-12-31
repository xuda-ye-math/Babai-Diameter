import BabaiDiameter.LogLog.RecordsAdvanceSlice

/-! Conjugation sends the residual of the sliced table into the residual
of the target. The short conjugates therefore supply an observed subgroup. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical
namespace Records
variable {s : Scales} {f h : Frame s} {A E F T : Finset f.Q}

theorem slice_central {z : f.Q}
    (cen : z ∈ centralizer (residual s.B (closure (E:Set f.Q)) : Set f.Q)) :
    closure ((fun g => g*z*g⁻¹) '' (F:Set f.Q)) ≤
      centralizer (residual s.B (closure (slice A E F:Set f.Q)) : Set f.Q) := by
  apply (closure_le _).mpr
  rintro _ ⟨g,hg,rfl⟩
  let φ := (MulAut.conj g⁻¹).toMonoidHom
  have inc : (closure (slice A E F:Set f.Q)).map φ ≤ closure (E:Set f.Q) := by
    apply map_le_iff_le_comap.mpr
    apply (closure_le _).mpr
    intro u hu
    have mem := (Finset.mem_filter.mp hu).2 g hg
    change g⁻¹*u*(g⁻¹)⁻¹ ∈ closure (E:Set f.Q)
    rw [inv_inv]
    exact subset_closure mem
  have moved := residual_mono s.B inc
  rw [← residual_map] at moved
  apply mem_centralizer_iff.mpr
  intro a ha
  have c : Commute (φ a) z := mem_centralizer_iff.mp cen _ (moved ⟨_,ha,rfl⟩)
  have eq : g*φ a*g⁻¹ = a := by
    change g*(g⁻¹*a*(g⁻¹)⁻¹)*g⁻¹ = a
    group
  exact eq ▸ (c.conj g).eq

theorem passage_observes {L : Subgroup f.Q} (p : View.Passage s.B f.view h.view L)
    {z : f.Q} (hz : z ∈ centralizer (residual s.B L : Set f.Q)) : f.Observes h z := by
  intro d hd
  have mem : f.view.q d ∈ residual s.B L := by
    rw [← p.image]
    change d.val ∈ residual s.B h.H at hd
    rw [← residual_subtype] at hd
    obtain ⟨x,hx,e⟩ := hd
    have eq : inclusion p.sub x = d := Subtype.ext e
    exact ⟨x,hx,congrArg f.view.q eq⟩
  exact (mem_centralizer_iff.mp hz _ mem).symm

theorem slice_certificate (fit : ball A (8*s.W^5) ⊆ f.V.sets s.short)
    {z : f.Q} (sz : z ∈ f.V.sets ((s.P:ℝ)^6))
    (cen : z ∈ centralizer (residual s.B (closure (E:Set f.Q)) : Set f.Q))
    (sub : F ⊆ ball A (s.W^5/10))
    (big : ¬ Small s.B (closure ((fun g => g*z*g⁻¹) '' (F:Set f.Q))))
    (p : View.Passage s.B f.view h.view (closure (slice A E F:Set f.Q))) :
    Certificate f h := by
  refine ⟨_,big,⟨_,rfl,?_⟩,fun x hx => passage_observes p (slice_central cen hx)⟩
  rintro _ ⟨g,hg,rfl⟩
  have le : s.W^5/10 ≤ 8*s.W^5 := by linarith only [pow_nonneg s.Wp.le 5]
  have sg := f.V.mono s.short_le_six (fit (ball_mono le (sub hg)))
  have nn := pow_nonneg s.Pp.le 6
  have cost : 2*(s.P:ℝ)^6+(s.P:ℝ)^6 ≤ (s.P:ℝ)^9 := by
    apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 7 ≤ 9))
    rw [pow_succ' (s.P:ℝ) 6]
    linarith only [mul_le_mul_of_nonneg_right (by linarith only [s.P_large] :
      3 ≤ (s.P:ℝ)) nn]
  exact f.V.mono cost (f.V.conjugate nn nn sg sz)

end Records
end BabaiDiameter.LogLog
