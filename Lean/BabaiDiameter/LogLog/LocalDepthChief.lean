import BabaiDiameter.LogLog.LocalDepthTower
import BabaiDiameter.Layers.Elementary
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod

/-! The conjugation action on an elementary abelian chief factor.
The tower bound is applied at the prime itself, so the dimension bound
does not increase with the characteristic. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Subgroup Module

def LinearDepthInput : Prop :=
  ∀ (H V K : Type) [Group H] [Finite H] [Group V] [Group.IsSolvable V]
    [Field K] [Finite K] {d : ℕ}, 1 ≤ d →
    ∀ ρ : H →* Matrix (Fin d) (Fin d) K, Function.Injective ρ →
    ∀ f : H →* V, Function.Surjective f →
      Subgroup.derivedSeries V ⌈(10^9:ℝ) * log (2*(d:ℝ))⌉₊ = ⊥

namespace LocalDepth

private def aut_linear (p : ℕ) (A : Type) [CommGroup A] [Module (ZMod p) (Additive A)] :
    MulAut A →* End (ZMod p) (Additive A) where
  toFun u := (MonoidHom.toAdditive u.toMonoidHom).toZModLinearMap p
  map_one' := by apply LinearMap.ext; intro x; rfl
  map_mul' := by intro a b; apply LinearMap.ext; intro x; rfl

private theorem aut_injective (p : ℕ) (A : Type) [CommGroup A] [Module (ZMod p) (Additive A)] :
    Function.Injective (aut_linear p A) := by
  intro u v e
  apply MulEquiv.ext
  intro x
  exact Additive.ofMul.injective (LinearMap.congr_fun e (Additive.ofMul x))

private theorem aut_matrices_of_module (p : ℕ) [Fact p.Prime] (A : Type) [CommGroup A]
    [Finite A] [Nontrivial A] [Module (ZMod p) (Additive A)] :
    ∃ (d : ℕ) (ρ : MulAut A →* Matrix (Fin d) (Fin d) (ZMod p)),
      1 ≤ d ∧ Nat.card A = p ^ d ∧ Function.Injective ρ := by
  let b := Module.finBasis (ZMod p) (Additive A)
  let e := LinearMap.toMatrixAlgEquiv b
  refine ⟨finrank (ZMod p) (Additive A),e.toAlgHom.toMonoidHom.comp (aut_linear p A),finrank_pos,?_,
    e.injective.comp (aut_injective p A)⟩
  rw [Nat.card_congr (Additive.ofMul : A ≃ Additive A),
      Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_zmod]

private theorem aut_matrices {p : ℕ} [Fact p.Prime] {A : Type} [Group A] [Finite A]
    [IsMulCommutative A] [Nontrivial A] (kill : ∀ a : A, a^p = 1) :
    ∃ (d : ℕ) (ρ : MulAut A →* Matrix (Fin d) (Fin d) (ZMod p)),
      1 ≤ d ∧ Nat.card A = p ^ d ∧ Function.Injective ρ := by
  let _ : CommGroup A := { ‹Group A› with mul_comm := mul_comm' }
  have killed (x : Additive A) : p • x = 0 := by
    apply Additive.toMul.injective
    rw [toMul_nsmul,kill]
    rfl
  let _ : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule killed
  exact aut_matrices_of_module p A

variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G] {j L k : ℕ}

private theorem chief_action (lin : LinearDepthInput) (A : Subgroup G) (m : Layers.Minimal A)
    (bound : ∀ (p : ℕ), p.Prime → (∀ x : A, x^p = 1) → Nat.card A ≤ p ^ (L*j))
    (room : ∀ d : ℕ, 1 ≤ d → d ≤ L*j → ⌈(10^9:ℝ) * log (2*(d:ℝ))⌉₊ ≤ k) :
    Subgroup.derivedSeries G k ≤ centralizer (A : Set G) := by
  have : A.Normal := m.normal
  have : IsMulCommutative A := m.abelian
  have : Nontrivial A := A.nontrivial_iff_ne_bot.mpr m.nonzero
  obtain ⟨p,prime,killed⟩ := m.elementary
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨d,ρ,pos,eq,inj⟩ := aut_matrices killed
  have le := (Nat.pow_le_pow_iff_right prime.one_lt).mp (eq.ge.trans (bound p prime killed))
  let σ : G →* MulAut A := MulAut.conjNormal
  have : Finite σ.range := Finite.of_surjective _ σ.rangeRestrict_surjective
  have : Group.IsSolvable σ.range := Group.isSolvable_of_surjective σ.rangeRestrict_surjective
  have stop := lin σ.range σ.range (ZMod p) pos (ρ.comp σ.range.subtype)
    (inj.comp σ.range.subtype_injective) (MonoidHom.id _) Function.surjective_id
  have below : Subgroup.derivedSeries G k ≤ σ.ker := by
    rw [← MonoidHom.ker_rangeRestrict σ,← Subgroup.map_eq_bot_iff,
      Subgroup.map_derivedSeries_eq σ.rangeRestrict_surjective]
    exact bot_unique ((Subgroup.derivedSeries_antitone _ (room d pos le)).trans stop.le)
  intro g hg
  apply mem_centralizer_iff.mpr
  intro a ha
  have e : (σ g) (⟨a,ha⟩ : A) = ⟨a,ha⟩ := by
    rw [MonoidHom.mem_ker.mp (below hg)]
    rfl
  have u : g * a * g⁻¹ = a := (MulAut.conjNormal_apply g (⟨a,ha⟩ : A)).symm.trans
    (congrArg Subtype.val e)
  exact (mul_inv_eq_iff_eq_mul.mp u).symm

theorem Tower.cuts (t : Tower G j L) (lin : LinearDepthInput)
    (room : ∀ d : ℕ, 1 ≤ d → d ≤ L*j → ⌈(10^9:ℝ) * log (2*(d:ℝ))⌉₊ ≤ k) :
    Layers.Cuts (Subgroup.derivedSeries G k) := by
  apply Layers.cuts_of_sections
  intro N hN A m
  have onto := QuotientGroup.mk'_surjective N
  rw [Subgroup.map_derivedSeries_eq onto]
  exact chief_action lin A m (fun _ pr killed => t.section_card _ onto A pr.pos killed) room

end LocalDepth
end BabaiDiameter.LogLog
