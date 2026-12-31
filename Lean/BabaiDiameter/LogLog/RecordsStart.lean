import BabaiDiameter.LogLog.RecordsStartOrbit

/-! Start the centralizer test from a short orbit table. A failure gives
a certificate and a projected table lifted entirely from the given set. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical

theorem World.start {s : Scales} (w : World s) (f : Frame s) (A E : Finset f.Q)
    (adm : Admissible A) (al : A ⊆ f.V.sets s.short) (pos : 0 < log (A.card:ℝ))
    (one : 1 ∈ E) (es : ∀ u ∈ E, u⁻¹ ∈ E) (fit : E ⊆ f.V.sets s.short)
    (x : f.Q) (_nx : x ≠ 1) (keep : ∀ g ∈ ball A (8*s.W^5), g*x*g⁻¹ ∈ E)
    (test : ∀ y ∈ ball A 2, y ≠ 1 → ¬∀ g : f.Q, Commute (g*x*g⁻¹) y) :
    (∀ z ∈ f.V.sets ((s.P:ℝ)^6),
      z ∈ centralizer (residual s.B (closure (E:Set f.Q)) : Set f.Q) → z = 1) ∨
    ∃ (h : Frame s) (_ : h.Below f), Certificate f h ∧
      ∃ D : Finset h.Q, Admissible D ∧ log (A.card:ℝ)/(2*s.count:ℝ) ≤ log (D.card:ℝ) ∧
        ∀ z ∈ D, ∃ u : h.H, h.view.q u = z ∧ ∃ v : f.H, u.val = v.val ∧ f.view.q v ∈ E := by
  by_cases done : ∀ z ∈ f.V.sets ((s.P:ℝ)^6),
      z ∈ centralizer (residual s.B (closure (E:Set f.Q)) : Set f.Q) → z = 1
  · exact Or.inl done
  right
  push Not at done
  obtain ⟨z,sz,cen,nz⟩ := done
  have sx : x ∈ f.V.sets s.short := fit (by simpa using keep 1 (one_ball _ _))
  obtain ⟨g,hg,price⟩ := Records.start_orbit w adm al pos sx test
  let B := A.image fun a => a*(g*x*g⁻¹)*a⁻¹
  have cp : 0 < (s.count:ℝ) := Nat.cast_pos.mpr s.count_pos
  have bp : 0 < log (B.card:ℝ) := (div_pos pos (by positivity)).trans_le price
  have small := al.trans (f.V.mono s.short_le_six)
  have room := f.V.mono (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 10))
  obtain ⟨F,sub,_,bad⟩ := w.conjugators f A adm (small.trans room) z nz (room sz)
  let U := insert 1 F
  have uf : F ⊆ U := Finset.subset_insert _ _
  have us : U ⊆ ball A (s.W^5/10) := Finset.insert_subset (one_ball _ _) sub
  have non : ¬ Small s.B (Sparse.span z U) :=
    fun sm => bad (sm.subgroup (Subgroup.closure_mono
      (Set.image_mono (Finset.coe_subset.mpr uf))))
  let T := Records.slice E E U
  have te : T ⊆ E := Records.projected_sub (Finset.mem_insert_self _ _)
  have stays (u : f.Q) (hu : u ∈ B) : ∀ b ∈ ball A (2*s.W^5), b*u*b⁻¹ ∈ T :=
    Records.start_table w us keep hg hu
  have bt : B ⊆ T := fun u hu => by simpa using stays u hu 1 (one_ball _ _)
  let L := closure (T:Set f.Q)
  have inj (N : Subgroup f.Q) (le : N ≤ L) (norm : L ≤ Subgroup.normalizer (N:Set f.Q))
      (sm : Small s.B N) (u : f.Q) (hu : u ∈ B) (v : f.Q) (hv : v ∈ B)
      (hw : u⁻¹*v ∈ N) : u = v := by
    obtain ⟨a⟩ := w.amplified f
    have nn := zero_le_one.trans s.short_one
    have sw := f.V.mono (Records.diff_length s)
      (f.V.diff nn nn (fit (te (bt hu))) (fit (te (bt hv))))
    apply inv_mul_eq_one.mp
    apply kernel_test w.ready w.large f (w.data a) (w.normal f) s.count_pos s.count_le
      (w.orbits f) A adm (small.trans room) L N le norm sm hw sw
    intro b hb
    change (MulAut.conj b).toMonoidHom (u⁻¹*v) ∈ L
    rw [map_mul,map_inv]
    exact L.mul_mem (L.inv_mem (Subgroup.subset_closure (stays u hu b hb)))
      (Subgroup.subset_closure (stays v hv b hb))
  obtain ⟨h,p,D,admD,large,table⟩ := table_pass f T B (Records.slice_unit one)
    (Records.slice_symm es) bt bp (te.trans fit) rfl inj
  have cert : Certificate f h := ⟨Sparse.span z U,non,OneNear.certificate small sz us,
    fun a ha => Records.passage_observes p (Records.slice_central cen ha)⟩
  refine ⟨h,p.below,cert,D,admD,price.trans large,?_⟩
  intro y hy
  obtain ⟨u,rfl,hu⟩ := (table y).mp hy
  obtain ⟨v,e⟩ := p.prior_onto u
  refine ⟨v,by rw [← p.lift,e],inclusion p.sub v,rfl,?_⟩
  rw [← p.prior_val,e]
  exact te hu

end BabaiDiameter.LogLog
