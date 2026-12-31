import BabaiDiameter.LogLog.Accounts
import BabaiDiameter.LogLog.Internal

/-! Lift the short generators of a certificate to the original group.
Their residual is nontrivial and commutes with each later layer. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Layers Subgroup
open scoped Classical commutatorElement

def Certificate {s : Scales} (f g : Frame s) : Prop :=
  ∃ K : Subgroup f.Q, ¬ Small s.B K ∧ Controlled f.V ((s.P:ℝ)^9) K ∧
    ∀ z ∈ K, f.Observes g z

theorem certificate_pass {s : Scales} {f g : Frame s} {L : Subgroup f.Q}
    (p : View.Passage s.B f.view g.view L)
    (cert : ∃ K : Subgroup f.Q, ¬ Small s.B K ∧ Controlled f.V ((s.P:ℝ)^9) K ∧
      K ≤ Subgroup.centralizer (L:Set f.Q)) : Certificate f g := by
  obtain ⟨K,non,ctl,cen⟩ := cert
  refine ⟨K,non,ctl,?_⟩
  intro z hz u hu
  exact (mem_centralizer_iff.mp (cen hz) _ ((p.full u).mpr (residual_le s.B _ hu))).symm

theorem Certificate.lift {s : Scales} {f g : Frame s} (h : Certificate f g)
    (below : g.H ≤ f.H) :
    ∃ R : Subgroup s.a.G, ¬ Small s.B R ∧ R ≤ f.H ∧
      Controlled s.original ((s.P:ℝ)^9) R ∧ R ≤ Subgroup.centralizer (g.D:Set s.a.G) := by
  obtain ⟨K,non,⟨T,gen,short⟩,obs⟩ := h
  let S := {a : f.H | a.val ∈ s.original.sets ((s.P:ℝ)^9) ∧ f.view.q a ∈ T}
  let J := Subgroup.closure S
  have eq : f.view.q '' S = T := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨a,ha,rfl⟩
      exact ha.2
    intro z hz
    obtain ⟨a,ha,rfl⟩ := f.view.mem_balls.mp (short hz)
    exact ⟨a,⟨ha,hz⟩,rfl⟩
  have full : J.map f.view.q = K := by
    unfold J
    rw [MonoidHom.map_closure,eq,gen]
  refine ⟨J.map f.H.subtype,?_,map_subtype_le _,?_,?_⟩
  · intro sm
    apply non
    rw [← full]
    exact ((small_map f.H.subtype f.H.subtype_injective).mp sm).map f.view.q
  · refine ⟨f.H.subtype '' S,(MonoidHom.map_closure _ _).symm,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact ha.1
  rintro _ ⟨a,ha,rfl⟩
  exact f.pull below a (obs _ (full.le ⟨a,ha,rfl⟩))

theorem Certificate.layer {s : Scales} {f g : Frame s} (h : Certificate f g)
    (below : g.H ≤ f.H) (e : Estimates) (en : (e.n:ℝ) ≤ s.q) :
    ∃ L : Subgroup s.a.G, L ≠ ⊥ ∧ Deep s.B L ∧ L ≤ f.D ∧
      Controlled s.original ((s.P:ℝ)^10) L ∧ L ≤ Subgroup.centralizer (g.D:Set s.a.G) := by
  obtain ⟨R,non,sub,ctl,cen⟩ := h.lift below
  refine ⟨residual s.B R,non,deep_residual _ _,residual_mono s.B sub,?_,
    (residual_le _ _).trans cen⟩
  let : Fintype R := Fintype.ofFinite _
  have gen := Retention.restrict_gen ctl (by positivity) (s.a.card_le.trans s.XY)
  obtain ⟨T,eq,inc⟩ := (e.generate s.Y2 gen).1
  have room : (s.P:ℝ)^9 * (s.a.Y:ℝ)^e.n ≤ (s.P:ℝ)^10 := by
    rw [pow_succ (s.P:ℝ) 9]
    exact mul_le_mul_of_nonneg_left (s.Y_power (en.trans s.q_le)) (by positivity)
  refine ⟨R.subtype '' T,?_,?_⟩
  · rw [← MonoidHom.map_closure,eq,← s.B_eq,residual_subtype]
  rintro _ ⟨u,hu,rfl⟩
  exact s.original.mono room ((s.original.mem_restrict).mp (inc hu))

theorem Certificate.strict {s : Scales} {f g : Frame s} (h : Certificate f g)
    (below : g.H ≤ f.H) (e : Estimates) (en : (e.n:ℝ) ≤ s.q) :
    f.Strict g := by
  obtain ⟨K,non,⟨T,gen,short⟩,obs⟩ := h
  have letter : ∃ z ∈ T, z ≠ 1 := by
    by_contra! all
    have bot : K = ⊥ := by
      rw [← gen]
      exact bot_unique ((Subgroup.closure_le _).mpr (fun z hz => Subgroup.mem_bot.mpr (all z hz)))
    exact non (bot.symm ▸ small_solvable s.B (⊥ : Subgroup f.Q))
  obtain ⟨z,hz,nz⟩ := letter
  exact f.witness e en le_rfl below (f.V.mono (pow_le_pow_right₀ s.P1 (by decide))
    (short hz)) nz (obs _ (gen.le (Subgroup.subset_closure hz)))

theorem ordered_residuals {s : Scales} (e : Estimates) (en : (e.n:ℝ) ≤ s.q)
    {n : ℕ} (f g : Fin n → Frame s) (order : Ordered f g)
    (le : ∀ i, (g i).H ≤ (f i).H) (cert : ∀ i, Certificate (f i) (g i)) :
    ∃ L : Fin n → Subgroup s.a.G,
      (∀ i, L i ≠ ⊥ ∧ Deep s.B (L i) ∧ Controlled s.original ((s.P:ℝ)^10) (L i)) ∧
      ∀ i j, i < j → ∀ x ∈ L i, ∀ y ∈ L j, Commute x y := by
  choose L non deep sub ctl cen using fun i => (cert i).layer (le i) e en
  refine ⟨L,fun i => ⟨non i,deep i,ctl i⟩,?_⟩
  intro i j ij x hx y hy
  exact (mem_centralizer_iff.mp (cen i hx) _ (residual_mono s.B (order i j ij) (sub j hy))).symm

end BabaiDiameter.LogLog
