import BabaiDiameter.LogLog.RecordsAdvance

/-! If no nontrivial short difference centralizes the normal closure
of the seed, a tested conjugate has a large orbit under the alphabet. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical
namespace Records
variable {s : Scales} {f h : Frame s} {A E F T : Finset f.Q}

theorem diff_length (s : Scales) : s.short+s.short ≤ (s.P:ℝ)^10 := by
  apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 10))
  rw [Scales.short,pow_succ' (s.P:ℝ) 5]
  linarith only [mul_le_mul_of_nonneg_right
    (by linarith only [s.P_large] : 4 ≤ (s.P:ℝ)) (pow_nonneg s.Pp.le 5)]

theorem start_orbit (w : World s) (adm : Admissible A) (al : A ⊆ f.V.sets s.short)
    (pos : 0 < log (A.card:ℝ)) {x : f.Q} (sx : x ∈ f.V.sets s.short)
    (test : ∀ y ∈ ball A 2, y ≠ 1 → ¬∀ g : f.Q, Commute (g*x*g⁻¹) y) :
    ∃ g ∈ ball A (s.count:ℝ),
      log (A.card:ℝ)/(2*s.count:ℝ) ≤ log ((A.image (fun a => a*(g*x*g⁻¹)*a⁻¹)).card:ℝ) := by
  have le := s.short_le_six.trans (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 60))
  obtain ⟨F,words,num,extend⟩ := w.orbits f A x (al.trans (f.V.mono le)) (f.V.mono le sx)
  let p (g a : f.Q) := a*(g*x*g⁻¹)*a⁻¹
  rcases OneNear.split ⟨1,adm.unit⟩ p s.count_pos num with ⟨g,hg,big⟩|⟨D,_,sub,big,eq⟩
  · exact ⟨g,words hg,big⟩
  have small : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply inv_mul_eq_one.mp
    by_contra ne
    have len : a⁻¹*b ∈ ball A 2 := ball_mono (by norm_num : (1:ℝ)+1 ≤ 2)
      (mem_ball_mul zero_le_one zero_le_one (mem_ball_inv (subset_ball le_rfl (sub ha)))
        (subset_ball le_rfl (sub hb)))
    have nn := zero_le_one.trans s.short_one
    have sh := f.V.mono ((diff_length s).trans (pow_le_pow_right₀ s.P1 (by decide : 10 ≤ 60)))
      (f.V.diff nn nn (al (sub ha)) (al (sub hb)))
    apply test _ len ne
    intro g
    exact (extend _ sh (fun u hu => OneNear.difference (eq a ha b hb u hu)) g
      (adm.generates.ge (mem_top g))).symm
  have mp : 0 < (s.count:ℝ) := Nat.cast_pos.mpr s.count_pos
  exact False.elim (((div_pos pos (by positivity)).trans_le big).not_ge
    (log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast small)))

theorem projected_sub (unit : 1 ∈ F) : slice E E F ⊆ E := by
  intro u hu
  simpa using (Finset.mem_filter.mp hu).2 1 unit

theorem start_table (w : World s) (sub : F ⊆ ball A (s.W^5/10)) {x : f.Q}
    (keep : ∀ g ∈ ball A (8*s.W^5), g*x*g⁻¹ ∈ E)
    {g : f.Q} (hg : g ∈ ball A (s.count:ℝ))
    {u : f.Q} (hu : u ∈ A.image (fun a => a*(g*x*g⁻¹)*a⁻¹)) :
    ∀ b ∈ ball A (2*s.W^5), b*u*b⁻¹ ∈ slice E E F := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  intro b hb
  have wp := s.Wp
  have ag := mem_ball_mul zero_le_one (Nat.cast_nonneg s.count) (subset_ball le_rfl ha) hg
  have bg := mem_ball_mul (by positivity) (by positivity) hb ag
  have room : s.W^5/10+(2*s.W^5+(1+(s.count:ℝ))) ≤ 8*s.W^5 := by
    linarith only [slide_limit w,one_le_pow₀ (n:=5) s.W1]
  have inside : 2*s.W^5+(1+(s.count:ℝ)) ≤ 8*s.W^5 :=
    (le_add_of_nonneg_left (by positivity)).trans room
  let r := b*(a*g)
  rw [show b*(a*(g*x*g⁻¹)*a⁻¹)*b⁻¹ = r*x*r⁻¹ by unfold r; group]
  apply Finset.mem_filter.mpr
  refine ⟨subset_ball (by linarith only [Nat.cast_nonneg (α:=ℝ) s.count])
    (keep r (ball_mono inside bg)),?_⟩
  intro t ht
  rw [show t⁻¹*(r*x*r⁻¹)*t = (t⁻¹*r)*x*(t⁻¹*r)⁻¹ by group]
  exact keep _ (ball_mono room (mem_ball_mul (by positivity) (by positivity)
    (mem_ball_inv (sub ht)) bg))

end Records
end BabaiDiameter.LogLog
