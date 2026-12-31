import BabaiDiameter.LogLog.RecordsAdvanceSlice

/-! Find a short nonidentity element of the residual. The passage map is
then a record for the centralizer of this element. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical
namespace Records
variable {s : Scales} {f h : Frame s} {A E F T : Finset f.Q}

theorem short_residual (w : World s) {L : Subgroup f.Q}
    (ctl : Controlled f.V s.short L) (large : ¬ Small s.B L) :
    ∃ z ∈ residual s.B L, z ≠ 1 ∧ z ∈ f.V.sets ((s.P:ℝ)^6) := by
  let : Fintype L := Fintype.ofFinite _
  have gen := Retention.restrict_gen ctl (zero_le_one.trans s.short_one)
    (f.volume.trans s.XY)
  obtain ⟨U,eq,inc⟩ := (w.e.generate s.Y2 gen).1
  have full : closure (L.subtype '' U) = residual s.B L := by
    rw [← MonoidHom.map_closure,eq,← s.B_eq,residual_subtype]
  by_contra! h
  apply large
  unfold Small
  rw [← full]
  apply bot_unique
  apply (closure_le _).mpr
  rintro _ ⟨u,hu,rfl⟩
  have mem : L.subtype u ∈ residual s.B L :=
    full.le (subset_closure (Set.mem_image_of_mem L.subtype hu))
  have len := f.V.mono (s.generation_room w.ready.lifts)
    (f.V.mem_restrict.mp (inc hu))
  exact Subgroup.mem_bot.mpr (by_contra fun ne => h _ mem ne len)

theorem record_test {L : Subgroup f.Q} (p : View.Passage s.B f.view h.view L)
    (u v : L) (eq : p.ρ u = p.ρ v) {z : f.Q} (mem : z ∈ residual s.B L) :
    Commute (u.val⁻¹*v.val) z := by
  have ker : u⁻¹*v ∈ p.ρ.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,eq,inv_mul_cancel]
  rw [← residual_subtype] at mem
  obtain ⟨x,hx,rfl⟩ := mem
  exact congrArg L.subtype (mem_centralizer_iff.mp (p.ker_eq.le ker) _ hx).symm

variable {σ : ℝ} (d : Data s f s.count A T σ)
include d

theorem Data.descent_size {L : Subgroup f.Q} (gen : closure (T:Set f.Q) = L)
    (p : View.Passage s.B f.view h.view L) (D : Finset h.Q)
    (table : ∀ y, y ∈ D ↔ ∃ u : L, p.ρ u = y ∧ u.val ∈ T)
    (one : 1 ∈ T) {z : f.Q} (mem : z ∈ residual s.B L)
    (nz : z ≠ 1) (sz : z ∈ f.V.sets ((s.P:ℝ)^6)) :
    σ/(s.count:ℝ) ≤ log (D.card:ℝ) := by
  let r (u : f.Q) : h.Q := if a : u ∈ L then p.ρ ⟨u,a⟩ else 1
  have lift (u : f.Q) (hu : u ∈ T) : ∃ v : L, v.val = u ∧ r u = p.ρ v := by
    have e := gen.le (Subgroup.subset_closure hu)
    exact ⟨⟨u,e⟩,rfl,by simp [r,e]⟩
  have test (u : f.Q) (hu : u ∈ T) (v : f.Q) (hv : v ∈ T) (eq : r u = r v) :
      Commute (u⁻¹*v) z := by
    obtain ⟨u,rfl,ur⟩ := lift u hu
    obtain ⟨v,rfl,vr⟩ := lift v hv
    exact record_test p u v (ur.symm.trans (eq.trans vr)) mem
  have sub : T.image r ⊆ D := by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨u,rfl,ur⟩ := lift u hu
    exact (table _).mpr ⟨u,ur.symm,hu⟩
  have le : L ≤ closure (A:Set f.Q) := by
    rw [← gen]
    exact (closure_le _).mpr fun _ hu => word_mem
      (by positivity) (fun _ hx => subset_closure hx) (d.inside hu)
  have price := records_size d.large f d.mp d.ml d.chains A T d.short d.inside
    d.nodis d.rich z (le (residual_le _ _ mem)) nz sz r test
  have ne : (T.image r).Nonempty := ⟨_,Finset.mem_image_of_mem r one⟩
  rw [div_le_iff₀' (Nat.cast_pos.mpr s.count_pos)]
  exact price.trans (mul_le_mul_of_nonneg_left (log_le_log
    (Nat.cast_pos.mpr ne.card_pos) (Nat.cast_le.mpr (Finset.card_le_card sub)))
    (Nat.cast_nonneg _))

theorem Data.descend (w : World s) (fit : ball A (8*s.W^5) ⊆ f.V.sets s.short)
    (one : 1 ∈ T) (sym : ∀ x ∈ T, x⁻¹ ∈ T) (big : s.W^6 ≤ σ) :
    ∃ (h : Frame s) (_ : View.Passage s.B f.view h.view (closure (T:Set f.Q)))
      (D : Finset h.Q), Admissible D ∧ σ/(s.count:ℝ) ≤ log (D.card:ℝ) ∧
        ∀ z ∈ D, ∃ u : h.H, h.view.q u = z ∧ ∃ v : f.H, u.val = v.val ∧
          f.view.q v ∈ ball A (8*s.W^5) := by
  let L := closure (T:Set f.Q)
  have inside := d.inside.trans (ball_mono (slice_fits w))
  have ctl : Controlled f.V s.short L := ⟨T,rfl,Finset.coe_subset.mpr (inside.trans fit)⟩
  have large : ¬ Small s.B L := by
    apply records_large d.large f d.mp d.ml d.chains A T d.short d.inside d.nodis
      d.rich big _ (w.freeze f)
    intro _ small
    obtain ⟨a⟩ := w.amplified f
    have gen := ctl.mono (s.short_le_six.trans (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 35)))
    obtain ⟨R,norm,sol,_,size⟩ := radical_size w.ready (w.data a) L small gen
    exact ⟨R,norm,sol,size⟩
  obtain ⟨x,mem,nx,sx⟩ := short_residual w ctl large
  obtain ⟨h,p⟩ := Frame.descend ctl large
  obtain ⟨D,adm,table⟩ := passage_table T one sym rfl p
  refine ⟨h,p,D,adm,d.descent_size rfl p D table one mem nx sx,?_⟩
  intro z hz
  obtain ⟨u,rfl,hu⟩ := (table z).mp hz
  obtain ⟨y,e⟩ := p.prior_onto u
  refine ⟨y,by rw [← p.lift,e],inclusion p.sub y,rfl,?_⟩
  rw [← p.prior_val,e]
  exact inside hu

end Records
end BabaiDiameter.LogLog
