import BabaiDiameter.LogLog.SocleBase
import BabaiDiameter.LogLog.Small
import BabaiDiameter.LogLog.Power

/-! The small-factor cutoff and simultaneous lifts through a semisimple base.
Schreier generators for the restricted kernel use the same word bound as the lifts,
up to a factor of three. -/
set_option autoImplicit false

noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers
open scoped commutatorElement

def factorLimit (Z : ℝ) := log 2 * (log Z / log 2) ^ (5/2:ℝ)

namespace SocleLift

def exponent : ℕ := ⌈gapCost / log 2⌉₊

theorem small_limit {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {Z : ℝ} (lo : 2 ≤ Z) (na : ¬ IsMulCommutative G)
    (sm : Small (factorLimit Z) (⊤ : Subgroup G)) : Coordinates.Limit G (Z^exponent) := by
  have cut : log (Nat.card G) ≤ factorLimit Z := by
    by_contra! bad
    exact top_ne_bot (bot_unique (((simple_deep na bad).le le_rfl).trans sm.le))
  have b : 1 ≤ log Z / log 2 :=
    (one_le_div (log_pos (by norm_num))).mpr (log_le_log (by norm_num) lo)
  intro A gen
  have pos : 0 < Z := by linarith
  apply (log_le_log_iff (Nat.cast_pos.mpr (Vtlean.FiniteSimple.diam_pos gen))
    (pow_pos pos exponent)).mp
  rw [log_pow]
  refine (short_diameter_window na gen (zero_le_one.trans b) cut).trans ?_
  calc
    _ ≤ gapCost * (log Z / log 2) ^ (1:ℝ) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le b (by norm_num)) gapCost_pos.le
    _ = gapCost / log 2 * log Z := by rw [rpow_one]; ring
    _ ≤ exponent * log Z :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (log_nonneg (by linarith))

theorem lift {J F : Type*} [Group J] [Finite J] [Group F] [Finite F]
    {A : Subgroup J} {V : BallSystem J} {r Z : ℝ}
    (lo : 2 ≤ Z) (size : log (Nat.card J) ≤ Z) (rn : 0 ≤ r)
    (ctl : Controlled V r A) (φ : J →* F) (img : A.map φ = Socle.soc F)
    (red : Socle.Reduced F) (sm : Small (factorLimit Z) (⊤ : Subgroup F)) :
    Controlled V (3*(40000*Z^7*Z^exponent*r)) (φ.ker ⊓ A) ∧
    ∀ x ∈ Socle.soc F, ∃ y ∈ V.sets (40000*Z^7*Z^exponent*r), φ y = x := by
  classical
  obtain ⟨I,fi,T,gt,ft,st,na,⟨e⟩⟩ := red.split
  let q : A →* Socle.soc F := (φ.comp A.subtype).codRestrict _
    fun x => img.le ⟨x.val,x.property,rfl⟩
  have surq : Function.Surjective q := by
    intro z
    obtain ⟨x,hx,h⟩ := img.ge z.property
    exact ⟨⟨x,hx⟩,Subtype.ext h⟩
  let p := e.symm.toMonoidHom.comp q
  have sur : Function.Surjective p := e.symm.surjective.comp surq
  let : Fintype A := Fintype.ofFinite _
  have g := Retention.restrict_gen ctl rn size
  have psize := InnerKernel.size_quotient sur g.size
  have ss : Small (factorLimit Z) (⊤ : Subgroup (Socle.soc F)) :=
    small_top.mpr (sm.subgroup le_top)
  have prod := ss.onto e.symm.toMonoidHom e.symm.surjective
  have limits (i : I) : Coordinates.Limit (T i) (Z^exponent) :=
    small_limit lo (na i) (prod.onto (Pi.evalMonoidHom T i) (Coordinates.onto T i))
  have b : 1 ≤ Z := by linarith
  have t : 1 ≤ Z^exponent := one_le_pow₀ b
  have l := InnerKernel.enlarge b t
  have lifts := InnerKernel.image_lift g sur (zero_le_one.trans l)
    (Coordinates.direct na psize b t limits)
  have control := Retention.outside
    (lifts.controlled (InnerKernel.extend_gen g (le_mul_of_one_le_left rn l)))
  have eq : p.ker = φ.ker.subgroupOf A := by
    unfold p q
    rw [MonoidHom.ker_comp_of_injective _ _ e.symm.injective,MonoidHom.ker_codRestrict]
    rfl
  rw [eq,subgroupOf_map_subtype] at control
  refine ⟨control,?_⟩
  intro x hx
  obtain ⟨y,hy,ey⟩ := lifts (e.symm ⟨x,hx⟩)
  exact ⟨y.val,V.mem_restrict.mp hy,congrArg Subtype.val (e.symm.injective ey)⟩

end SocleLift
end BabaiDiameter.LogLog
