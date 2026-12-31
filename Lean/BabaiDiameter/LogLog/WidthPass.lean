import BabaiDiameter.LogLog.Chains
import BabaiDiameter.LogLog.Transition

/-! A symmetric table passes to a generating table in a new frame.
Two disjoint elements yield commuting residuals. Their widths add,
so one passage reduces the current width by at least a factor of two. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Vtlean.NonVN Subgroup Layers
open scoped Classical

variable {s : Scales}

theorem passage_table {f g : Frame s} (T : Finset f.Q) (unit : 1 ∈ T)
    (symm : ∀ z ∈ T, z⁻¹ ∈ T) {L : Subgroup f.Q}
    (gen : Subgroup.closure (T:Set f.Q) = L) (p : View.Passage s.B f.view g.view L) :
    ∃ A : Finset g.Q, Admissible A ∧ ∀ y, y ∈ A ↔ ∃ u : L, p.ρ u = y ∧ u.val ∈ T := by
  let C := L.subtype ⁻¹' (T:Set f.Q)
  have top : Subgroup.closure C = ⊤ := by
    apply Subgroup.map_injective L.subtype_injective
    rw [MonoidHom.map_closure,Subgroup.map_top,range_subtype]
    have eq : L.subtype '' C = (T:Set f.Q) := Set.image_preimage_eq_of_subset (by
      rw [← MonoidHom.coe_range,range_subtype]
      exact gen ▸ subset_closure)
    rw [eq,gen]
  let A := (p.ρ '' C).toFinset
  have eq (y : g.Q) : y ∈ A ↔ ∃ u : L, p.ρ u = y ∧ u.val ∈ T := by
    rw [show A = (p.ρ '' C).toFinset from rfl,Set.mem_toFinset]
    exact exists_congr fun _ => and_comm
  refine ⟨A,⟨(eq 1).mpr ⟨1,map_one _,unit⟩,?_,?_⟩,eq⟩
  · intro y hy
    obtain ⟨u,rfl,hu⟩ := (eq y).mp hy
    exact (eq _).mpr ⟨u⁻¹,map_inv _ _,symm _ hu⟩
  · unfold A
    rw [Set.coe_toFinset,← MonoidHom.map_closure,top,map_top_of_surjective _ p.onto]

private theorem table_stage (x : Stage s) (cut : Cutoff s.a.A s.P)
    (ready : x.Ready cut) {t : ℝ} (tp : 0 < t) (hi : t ≤ s.U)
    (B : Set x.f.Q) (sub : B ⊆ (ball x.A t : Set x.f.Q))
    (big : ¬ Small s.B (Subgroup.closure B)) :
    ∃ y : Stage s, View.Passage s.B x.f.view y.f.view (Subgroup.closure B) ∧
      y.r = x.r*t ∧ y.δ cut ≤ x.δ cut := by
  let T := {z : x.f.Q | z = 1 ∨ z ∈ B ∨ z⁻¹ ∈ B}.toFinset
  have mem (z : x.f.Q) : z ∈ T ↔ z = 1 ∨ z ∈ B ∨ z⁻¹ ∈ B := Set.mem_toFinset
  have unit : 1 ∈ T := (mem _).mpr (.inl rfl)
  have symm (z : x.f.Q) (hz : z ∈ T) : z⁻¹ ∈ T := by
    rcases (mem _).mp hz with rfl|hz|hz
    · simpa only [inv_one] using unit
    · exact (mem _).mpr (.inr (.inr (by rwa [inv_inv])))
    · exact (mem _).mpr (.inr (.inl hz))
  have gen : Subgroup.closure (T : Set x.f.Q) = Subgroup.closure B := by
    apply le_antisymm ((Subgroup.closure_le _).mpr ?_)
      (Subgroup.closure_mono fun _ h => (mem _).mpr (.inr (.inl h)))
    intro z hz
    rcases (mem _).mp hz with rfl|h|h
    · exact one_mem _
    · exact subset_closure h
    · exact (Subgroup.inv_mem_iff _).mp (subset_closure h)
  have motion (z : x.f.Q) (hz : z ∈ T) : z ∈ x.balls.sets t := by
    rcases (mem _).mp hz with rfl|h|h
    · exact x.balls.one tp.le
    · exact x.words tp.le (sub h)
    · exact x.balls.inv_iff.mp (x.words tp.le (sub h))
  have ctl : Controlled x.f.V s.short (Subgroup.closure B) :=
    ⟨T,gen,fun z hz => x.short cut ready hi (motion z hz)⟩
  obtain ⟨g,p⟩ := Frame.descend ctl big
  obtain ⟨A,good,eq⟩ := passage_table T unit symm gen p
  have lift : x.Liftable p.below x.v t A := by
    apply x.passage_lift x.v p
    intro z hz
    obtain ⟨u,rfl,hu⟩ := (eq z).mp hz
    exact ⟨u,rfl,motion _ hu⟩
  exact ⟨x.transfer p.below x.v tp good lift,p,rfl,
    x.transfer_static p.below tp good cut lift⟩

private theorem residual_comm {f g k : Frame s} {B C : Set f.Q}
    (p : View.Passage s.B f.view g.view (Subgroup.closure B))
    (q : View.Passage s.B f.view k.view (Subgroup.closure C))
    (comm : ∀ u ∈ B, ∀ v ∈ C, Commute u v) :
    ⁅g.D,k.D⁆ = ⊥ := by
  have cen : Subgroup.closure B ≤ Subgroup.centralizer (Subgroup.closure C : Set f.Q) := by
    rw [centralizer_closure,Subgroup.closure_le]
    exact fun u hu => mem_centralizer_iff.mpr fun v hv => (comm u hu v hv).eq.symm
  apply commutator_eq_bot_iff_le_centralizer.mpr
  intro z hz
  have inH : z ∈ g.H := residual_le s.B g.H hz
  let a : f.H := ⟨z,p.sub inH⟩
  apply f.pull q.sub a
  intro d hd
  exact (mem_centralizer_iff.mp (cen ((p.full a).mpr inH)) _
    ((q.full d).mpr (residual_le s.B k.H hd))).symm

theorem width_drop (x : Stage s) (cut : Cutoff s.a.A s.P)
    (ready : x.Ready cut) (small : x.b ≤ s.bStar) (M : ℝ)
    (e : Estimates) (en : (e.n:ℝ) ≤ s.q) {a : ℝ} (lo : 1 ≤ a)
    (hi : a + 2*s.W^5 ≤ (s.U:ℝ)) (size : log (a+2*s.W^5) ≤ 2*s.Z)
    (sparse : ∀ z ∈ x.f.V.sets ((s.P:ℝ)^10), z ≠ 1 →
      ¬Small s.B (Subgroup.closure ((fun g => g*z*g⁻¹) '' (ball x.A (s.W^5):Set x.f.Q))))
    (u v : x.f.Q) (hu : u ∈ ball x.A a) (hv : v ∈ ball x.A a)
    (nu : u ≠ 1) (nv : v ≠ 1) (comm : ∀ g : x.f.Q, Commute (g*u*g⁻¹) v) :
    x.Free cut M := by
  let B (z : x.f.Q) := (fun g => g*z*g⁻¹) '' (ball x.A (s.W^5):Set x.f.Q)
  have ap := zero_lt_one.trans_le lo
  have wp := pow_pos s.Wp 5
  have tp : 0 < a + 2*s.W^5 := by positivity
  have bound : s.short ≤ (s.P:ℝ)^10 := by
    apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 10))
    rw [Scales.short,pow_succ' (s.P:ℝ) 5]
    exact mul_le_mul_of_nonneg_right (by linarith only [s.P_large]) (pow_nonneg s.Pp.le 5)
  have descend (z : x.f.Q) (hz : z ∈ ball x.A a) (nz : z ≠ 1) :
      ∃ y : Stage s, View.Passage s.B x.f.view y.f.view (Subgroup.closure (B z)) ∧
        y.r = x.r*(a+2*s.W^5) ∧ y.δ cut ≤ x.δ cut := by
    have au : a ≤ s.U := le_trans (le_add_of_nonneg_right (by positivity)) hi
    have short := x.f.V.mono bound (x.short cut ready au (x.words ap.le hz))
    apply table_stage x cut ready tp hi _ _ (sparse z short nz)
    rintro _ ⟨g,hg,rfl⟩
    rw [add_comm a]
    exact (wordBalls x.A).conjugate wp.le ap.le hg hz
  obtain ⟨y,p,yr,yd⟩ := descend u hu nu
  obtain ⟨z,q,zr,zd⟩ := descend v hv nv
  have sum : y.f.w + z.f.w ≤ x.f.w := by
    apply y.f.w_add p.sub q.sub
    apply residual_comm p q
    rintro _ ⟨g,_,rfl⟩ _ ⟨h,_,rfl⟩
    have eq : h * (h⁻¹*g*u*(h⁻¹*g)⁻¹) * h⁻¹ = g*u*g⁻¹ := by group
    have c := (comm (h⁻¹*g)).conj h
    rw [eq] at c
    exact c
  have finish (w : Stage s) (below : w.f.Below x.f)
      (r : w.r = x.r*(a+2*s.W^5)) (d : w.δ cut ≤ x.δ cut)
      (half : 2*w.f.w ≤ x.f.w) : x.Free cut M := by
    refine ⟨w,below,d.trans (x.stay cut),.halve small ?_ ?_⟩
    · change 2 * max (w.f.w:ℝ) 1 ≤ max (x.f.w:ℝ) 1
      have pos : 1 ≤ (w.f.w:ℝ) := by exact_mod_cast w.f.w_pos e en
      rw [max_eq_left pos]
      exact le_trans (by exact_mod_cast half) (le_max_left _ _)
    · change log (w.r / x.r) ≤ 2*s.Z
      rwa [r,mul_div_cancel_left₀ _ x.rp.ne']
  rcases le_total y.f.w z.f.w with h|h
  · exact finish y p.below yr yd (by omega)
  · exact finish z q.below zr zd (by omega)

end BabaiDiameter.LogLog
