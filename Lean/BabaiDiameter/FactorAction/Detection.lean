import BabaiDiameter.FactorAction.Route

/-! A nonabelian simple quotient of a finite product detects a single factor. -/
set_option autoImplicit false
namespace BabaiDiameter.FactorAction
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}
variable {T : ι → Type*} [∀ i, Group (T i)] {i j k : ι}
  {q : G →* MulAut (∀ i, T i)} {u v : ∀ i, T i} {f g : MulAut (∀ i, T i)}

variable [Finite ι] [∀ i, IsSimpleGroup (T i)] [IsSimpleGroup H]

theorem detects (na : ∀ i, ¬ IsMulCommutative (T i)) (nh : ¬ IsMulCommutative H)
    {p : (∀ i, T i) →* H} (onto : Function.Surjective p) :
    ∃ i, ∀ v, p v = 1 ↔ v i = 1 := by
  classical
  have m : ∃ (i : ι) (x : T i), p (Pi.mulSingle i x) ≠ 1 := by
    by_contra! h
    obtain ⟨y,hy⟩ := exists_ne (1:H)
    obtain ⟨v,rfl⟩ := onto y
    exact hy (MonoidHom.mem_ker.mp (Subgroup.pi_mem_of_mulSingle_mem v
      (fun i => MonoidHom.mem_ker.mpr (h i (v i))) : v ∈ p.ker))
  obtain ⟨i,x,h⟩ := m
  let N := (Pi.evalMonoidHom T i).ker
  have normal : (N.map p).Normal := Subgroup.Normal.map inferInstance _ onto
  have bot : N.map p = ⊥ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right
    intro top
    apply h
    apply Subgroup.mem_bot.mp
    rw [← Sections.centerless nh]
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z,hz,rfl⟩ := (show y ∈ N.map p from top.symm ▸ Subgroup.mem_top y)
    rw [← map_mul,← map_mul,Coordinates.commute (show z i = 1 from MonoidHom.mem_ker.mp hz)]
  refine ⟨i,fun v => ⟨fun e => ?_,fun a => ?_⟩⟩
  · by_contra k
    exact h (MonoidHom.mem_ker.mp (Sections.coordinate (na i) (MonoidHom.mem_ker.mpr e) k x))
  · have l : p v ∈ N.map p := ⟨v,MonoidHom.mem_ker.mpr a,rfl⟩
    exact Subgroup.mem_bot.mp (bot ▸ l)

theorem exists_route (na : ∀ i, ¬ IsMulCommutative (T i))
    (f : MulAut (∀ i, T i)) (i : ι) : ∃ j, Route f i j := by
  classical
  let p := (Pi.evalMonoidHom T i).comp f.symm.toMonoidHom
  obtain ⟨j,h⟩ := detects na (na i) (p:=p) ((Coordinates.onto T i).comp f.symm.surjective)
  exact ⟨j,fun v => by simpa only [p,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply,Pi.evalMonoidHom_apply] using (h (f v)).symm⟩

end BabaiDiameter.FactorAction
