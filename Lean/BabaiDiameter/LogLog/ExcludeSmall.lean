import BabaiDiameter.LogLog.ExcludeAbelian

/-! The conjugation action on a small normal subgroup modulo its soluble
radical is trivial on the residual. The remaining commutator is soluble. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Exclude
open Real Subgroup Layers
open scoped commutatorElement

variable {G : Type} [Group G]

theorem characteristic {R : Subgroup G} [R.Normal] [Group.IsSolvable R]
    (red : Socle.Reduced (G ⧸ R)) : R.Characteristic := by
  apply characteristic_iff_map_le.mpr
  intro u
  let f := (QuotientGroup.mk' R).comp u.toMonoidHom
  have sur : Function.Surjective f := (QuotientGroup.mk'_surjective R).comp u.surjective
  have sol : Group.IsSolvable (R.map f) :=
    Group.isSolvable_of_surjective (f.subgroupMap_surjective R)
  have eq := red _ (Normal.map (inferInstance : R.Normal) f sur) sol
  unfold f at eq
  rwa [← Subgroup.map_map,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk'] at eq

theorem induced (R : Subgroup G) [R.Normal] (ch : R.Characteristic) :
    ∃ δ : MulAut G →* MulAut (G ⧸ R), ∀ (x : MulAut G) (y : G),
      δ x (QuotientGroup.mk' R y) = QuotientGroup.mk' R (x y) := by
  let act (x : MulAut G) := QuotientGroup.congr R R x (characteristic_iff_map_eq.mp ch x)
  have eq (x : MulAut G) (y : G) :
      act x (QuotientGroup.mk' R y) = QuotientGroup.mk' R (x y) :=
    QuotientGroup.congr_mk' R R x _ y
  refine ⟨⟨⟨act,?_⟩,?_⟩,eq⟩
  · apply MulEquiv.ext
    intro z
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective R z
    exact eq 1 y
  · intro x y
    apply MulEquiv.ext
    intro z
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective R z
    change act (x*y) (QuotientGroup.mk' R a) = act x (act y (QuotientGroup.mk' R a))
    rw [eq,eq,eq]
    rfl

variable [Finite G] {s : Scales} {V : BallSystem G}

theorem action (c : Core s V) {J : Subgroup G} [J.Normal]
    {R : Subgroup J} [R.Normal] [Group.IsSolvable R] (red : Socle.Reduced (J ⧸ R))
    (size : log (Nat.card (MulAut (J ⧸ R))) ≤ s.B) :
    Group.IsSolvable (⁅(⊤ : Subgroup G),J⁆ : Subgroup G) := by
  obtain ⟨δ,eq⟩ := induced R (characteristic red)
  let q := δ.comp (MulAut.conjNormal (H:=J))
  have sub : (⊤ : Subgroup G) ≤ q.ker := by
    have sm : Small s.B ((⊤ : Subgroup G).map q) := (small_order size).subgroup le_top
    have k := (small_iff_ker _ q).mp sm
    rwa [c.full] at k
  have le : ⁅(⊤ : Subgroup G),J⁆ ≤ R.map J.subtype := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    let a : J := ⟨y,hy⟩
    let u : MulAut J := MulAut.conjNormal x
    have trivial : δ u = 1 := MonoidHom.mem_ker.mp (sub hx)
    have fixed : QuotientGroup.mk' R (u a) = QuotientGroup.mk' R a := by
      rw [← eq,trivial,MulAut.one_apply]
    refine ⟨u a * a⁻¹,?_,rfl⟩
    rw [← QuotientGroup.ker_mk' R]
    apply MonoidHom.mem_ker.mpr
    rw [map_mul,map_inv,fixed,mul_inv_cancel]
  have : Group.IsSolvable (R.map J.subtype) :=
    Group.isSolvable_of_surjective (J.subtype.subgroupMap_surjective R)
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective le)

variable {e : Estimates} {I : Type} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}

theorem Data.small (h : Data s V M) (r : Ready e s) (c : Core s V)
    {J : Subgroup G} [J.Normal] (sm : Small s.B J) (ctl : Controlled V ((s.P:ℝ)^35) J) :
    J = ⊥ := by
  obtain ⟨R,n,sol,red,size,_⟩ := h.quotient r J (.inl ⟨sm,ctl⟩)
  have := action c red size
  have bot := h.soluble r c (h.commutator c.short (by decide) c.short ctl)
  exact bot_unique ((le_centralizer_iff.mp
    (commutator_eq_bot_iff_le_centralizer.mp bot)).trans c.cen.le)

end BabaiDiameter.LogLog.Exclude
