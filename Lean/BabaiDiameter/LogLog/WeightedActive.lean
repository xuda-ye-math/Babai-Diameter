import BabaiDiameter.LogLog.WeightedTensor
import BabaiDiameter.LogLog.WeightedQuasisimple
import BabaiDiameter.Summands.Internal
import BabaiDiameter.Summands.Correction

/-! Total logarithmic order of the simple factors acting on one irreducible
summand of a central cover. The same estimate applies to any subset of them. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup Sections Summands Module
open scoped Classical commutatorElement

variable {G ι : Type} [Group G] [Finite ι] {T : ι → Type} [∀ i, Group (T i)]
  [∀ i, IsSimpleGroup (T i)] {q : G →* (∀ i, T i)}
  {D : Subgroup G} {S R : Set ι} {F : BallSystem G} {r : ℝ}

theorem Weighted.central_projection (na : ∀ i, ¬ IsMulCommutative (T i))
    (c : Cover F q (block T S) r D) {i : ι} (hi : i ∈ S) :
    ∃ f : internal q D i →* T i,
      Function.Surjective f ∧ f.ker ≤ Subgroup.center (internal q D i) := by
  let A := internal q D i
  let p := (q.comp D.subtype).comp A.subtype
  have im : p.range = factor T i := by
    unfold p
    rw [MonoidHom.range_comp,Subgroup.range_subtype,← Subgroup.map_map]
    exact (above_factor c na hi).image
  let f := (Pi.evalMonoidHom T i).comp p
  refine ⟨f,?_,?_⟩
  · intro y
    have hy : Pi.mulSingle i y ∈ p.range := im.ge (inject_mem (Set.mem_singleton i) y)
    obtain ⟨x,e⟩ := hy
    exact ⟨x,show p x i = y by rw [e,Pi.mulSingle_eq_same]⟩
  · intro x hx
    have eq : p x = 1 :=
      eval_injective i (im.le ⟨x,rfl⟩) (Subgroup.one_mem _) ((MonoidHom.mem_ker.mp hx).trans
        (map_one (Pi.evalMonoidHom T i)).symm)
    have z : x.val ∈ Subgroup.center D := c.central.restricted (MonoidHom.mem_ker.mpr eq)
    exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext (Subgroup.mem_center_iff.mp z y.val)

variable [Finite G] [∀ i, Finite (T i)] {C : ℝ}
  {I : Type} [Fintype I] [DecidableEq I]

theorem weighted_active (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (red : ∀ i, ¬ IsAlternatingCopy (T i) ∨ Nat.card (T i) ≤ 60)
    (c : Cover F q (block T S) r D) {σ : UnitaryRep D I} (irr : σ.IsIrreducible)
    (sub : R ⊆ S) (act : ∀ i ∈ R, ∃ x ∈ internal q D i, σ x ≠ 1) :
    weightSum T R ≤ 100*C*log (2*Fintype.card I)^2 := by
  have := irr.nonempty
  let B := fun i => internal q D i
  let ρ : ∀ i, Representation ℂ (B i) (I → ℂ) :=
    fun i => σ.toRepresentation.comp (B i).subtype
  let L := (Set.toFinite R).toFinset
  have mem (i) (hi : i ∈ L) : i ∈ R := (Set.toFinite R).mem_toFinset.mp hi
  have cost (i) (hi : i ∈ L) (d) (dp : 0 < d) (φ : UnitaryRep (B i) (Fin d))
      (nt : ∃ g, φ g ≠ 1) : log (Nat.card (T i)) ≤ 100*C*log d ^ 2 := by
    have h := sub (mem i hi)
    have : Group.IsPerfect (B i) := Summands.perfect c na h
    obtain ⟨f,onto,cen⟩ := Weighted.central_projection na c h
    exact Weighted.factor_cost degree ch (na i) (red i) f onto cen dp φ nt
  have comm (i) (_ : i ∈ L) (j) (_ : j ∈ L) (ne : i ≠ j) (x : B i) (y : B j) (v : I → ℂ) :
      ρ i x (ρ j y v) = ρ j y (ρ i x v) := by
    have t : y.val * x.val = x.val * y.val :=
      mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp
        (Summands.commute c ne) x.property) y.val y.property
    change σ.toRepresentation x.val (σ.toRepresentation y.val v) =
      σ.toRepresentation y.val (σ.toRepresentation x.val v)
    rw [← mul_apply_eq_comp,← map_mul,← t,map_mul,mul_apply_eq_comp]
  have free (i) (hi : i ∈ L) (v : I → ℂ) (fix : ∀ g, ρ i g v = v) : v = 0 := by
    obtain ⟨x,hx,nx⟩ := act i (mem i hi)
    exact no_fixed irr hx nx v (fun g hg => fix ⟨g,hg⟩)
  have rank := Weighted.tensor (w:=fun i => log (Nat.card (T i))) (a:=100*C)
    (by positivity) L cost ρ comm free
  rw [Module.finrank_pi] at rank
  apply rank.trans
  have pos : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg pos)
    (log_le_log (by positivity) (by linarith)) _) (by positivity)

end BabaiDiameter.LogLog
