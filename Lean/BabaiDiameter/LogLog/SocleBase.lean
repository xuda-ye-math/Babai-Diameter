import BabaiDiameter.Passes.Polynomial

/-! Short normal generators for the base of a semisimple quotient.
We retain the entire stable derived term of the inverse image of the socle.
This preserves every perfect subgroup in the kernel, including nonnormal ones. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup Layers
open scoped commutatorElement

namespace SocleBase
variable {J F H : Type*} [Group J] [Group F] [Group H]

theorem stable [Finite J] (U : Subgroup J) : ∃ n, ⁅term U n,term U n⁆ = term U n := by
  let R := Set.range (term U)
  obtain ⟨_,⟨n,rfl⟩,h⟩ := (Set.toFinite R).exists_minimal ⟨_,0,rfl⟩
  have sub := Subgroup.commutator_le_self (term U n)
  exact ⟨n,sub.antisymm (h ⟨n+1,Layers.succ _ _⟩ sub)⟩

theorem retains {U D : Subgroup J} (p : ⁅D,D⁆ = D) (u : D ≤ U) (n : ℕ) :
    D ≤ term U n := by
  induction n with
  | zero => exact u
  | succ n ih =>
    rw [Layers.succ]
    exact p.ge.trans (commutator_mono ih ih)

theorem image (φ : J →* F) (onto : Function.Surjective φ)
    {E : Subgroup F} (p : ⁅E,E⁆ = E) (n : ℕ) : (term (E.comap φ) n).map φ = E := by
  induction n with
  | zero => exact map_comap_eq_self_of_surjective onto _
  | succ n ih => rw [Layers.succ,Subgroup.map_commutator,ih,p]

theorem perfect [Group.IsPerfect H] {E : Subgroup F} (e : H ≃* E) : ⁅E,E⁆ = E := by
  let f := E.subtype.comp e.toMonoidHom
  have top : (⊤ : Subgroup H).map f = E := by
    rw [Subgroup.map_top,MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr e.surjective,Subgroup.map_top,range_subtype]
  rw [← top,← Subgroup.map_commutator,← _root_.commutator_def,Group.IsPerfect.commutator_eq_top]

theorem inner_eq [Finite F] (r : Socle.Reduced F) (e : H ≃* Socle.soc F) (φ : J →* F) :
    FactorAction.inner ((Socle.action e).comp φ) = (Socle.soc F).comap φ := by
  have eq (x : H) : Socle.action e (e x).val = MulAut.conj x := by
    apply MulEquiv.ext
    intro y
    apply e.injective
    apply Subtype.ext
    rw [Socle.action_eq,MulAut.conj_apply,map_mul,map_mul,map_inv]
    rfl
  ext x
  constructor
  · rintro ⟨y,hy⟩
    have k : (e y).val = φ x := Socle.faithful r e ((eq y).trans hy)
    exact Subgroup.mem_comap.mpr (k ▸ (e y).property)
  · intro hx
    obtain ⟨y,hy⟩ := e.surjective ⟨φ x,hx⟩
    refine ⟨y,?_⟩
    rw [← eq,hy]
    rfl

theorem regime {Z : ℝ} (lo : 2 ≤ Z) : Regime (10^20) (Z^(10^21 : ℕ)) := by
  have b : 1 ≤ Z := by linarith
  refine ⟨le_rfl,?_,one_le_pow₀ b⟩
  rw [log_pow]
  push_cast
  linarith only [Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num) lo)]

end SocleBase

theorem socle_base {C : ℝ} {b : ℕ} (degree : Expenses.DegreeBound.{0} C) (c : 1 ≤ C)
    (outer : Passes.OuterIndex.{0} b) :
    ∃ n : ℕ, ∀ {J F : Type} [Group J] [Finite J] [Group F] [Finite F]
      {V : BallSystem J} {S : Finset J} {s Z : ℝ},
      2 ≤ Z → Generating V S s Z → ∀ φ : J →* F, Function.Surjective φ →
      Socle.Reduced F → ∃ A : Subgroup J, A.Normal ∧ Controlled V (s*Z^n) A ∧
        A.map φ = Socle.soc F ∧ ∀ D : Subgroup J, ⁅D,D⁆ = D → D ≤ φ.ker → D ≤ A := by
  obtain ⟨a,ests⟩ := Passes.uniform degree c outer
  obtain ⟨m,cost⟩ := Passes.Poly.base a
  refine ⟨10^21 * m,?_⟩
  intro J F _ _ _ _ V S s Z lo g φ onto r
  let X := Z^(10^21 : ℕ)
  have t : Regime (10^20) X := SocleBase.regime lo
  have up : Z ≤ X := le_self_pow₀ (by linarith) (by decide)
  have gx : Generating V S s X := ⟨g.size.trans up,g.pos,g.short,g.gen⟩
  have estimates := ests X (by linarith only [t.large])
  obtain ⟨I,fi,T,gt,ft,st,na,⟨e⟩⟩ := r.split
  have : Group.IsPerfect (∀ i, T i) := Sections.product_perfect na
  have size : log (Nat.card (∀ i, T i)) ≤ X := by
    rw [Nat.card_congr e.toEquiv]
    exact Retention.restrict_size _ (InnerKernel.size_quotient onto gx.size)
  let U := (Socle.soc F).comap φ
  let δ := (Socle.action e).comp φ
  have eq : FactorAction.inner δ = U := SocleBase.inner_eq r e φ
  obtain ⟨k,stable⟩ := SocleBase.stable U
  have im : (term U k).map φ = Socle.soc F :=
    SocleBase.image φ onto (SocleBase.perfect e) k
  have sub : term U k ≤ FactorAction.inner δ := (Layers.le U k).trans eq.ge
  obtain ⟨A,n,keep,lower,ctl⟩ := FactorAction.reduction na (Passes.conclude t estimates)
    gx stable sub t.xpos (Socle.number size) (Socle.number size)
    (Passes.twice_ge t.xpos estimates.large) estimates.large
    (fun i => estimates.outer _ (na i) (Socle.each_size size i))
  refine ⟨A,n,ctl.mono ?_,le_antisymm (Subgroup.map_le_iff_le_comap.mpr (lower.trans eq.le))
    (im.ge.trans (Subgroup.map_mono keep)),?_⟩
  · rw [pow_mul,mul_comm s]
    exact mul_le_mul_of_nonneg_right (cost X t.large).2 g.pos
  · intro D p h
    exact (SocleBase.retains p (h.trans (ker_le_comap φ _)) k).trans keep

end BabaiDiameter.LogLog
