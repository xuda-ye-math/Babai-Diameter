import BabaiDiameter.Eigen.Reduction
import BabaiDiameter.Eigen.Scalar

/-! The irreducible linear group bound by induction on degree. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

open Subgroup Length
variable {x : ℝ}

theorem range_irreducible {ρ : G →* (V ≃ₗ[K] V)} (irr : Irreducible ρ) :
    Irreducible ρ.range.subtype := by
  intro v hv
  apply top_unique
  rw [← irr v hv]
  apply Submodule.span_mono
  rintro _ ⟨g,rfl⟩
  exact ⟨ρ.rangeRestrict g,rfl⟩

theorem lift_budget {k m n : ℕ} (lo : 2 ≤ k) (nz : 0 < m) (le : k*m ≤ n) :
    m < n ∧ k ≤ n ∧ (Length.allowance k + (Length.allowance m + 1) ≤
      Length.allowance n + 1) := by
  have small := lt_mul_of_one_lt_left nz (show 1 < k from lo)
  have pos : 0 < k := by omega
  have h := (Length.product pos nz).trans (Length.mono (by positivity) le)
  exact ⟨small.trans_le le,(Nat.le_mul_of_pos_right k nz).trans le,by omega⟩

universe u v
theorem subgroup {F : Type u} [Field F] [IsAlgClosed F] (p : Prior x)
    (n : ℕ) (fit : (n:ℝ) ≤ 1+2*x)
    {W : Type v} [AddCommGroup W] [Module F W] [FiniteDimensional F W] [Nontrivial W]
    (L : Subgroup (W ≃ₗ[F] W)) [Finite L] [Group.IsSolvable L]
    (irr : Irreducible L.subtype) (dim : finrank F W = n) :
    Subgroup.derivedSeries L (Length.allowance n + 1) = ⊥ := by
  induction n using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    subst n
    obtain ⟨D,norm,two,cover⟩ := Layers.self_centralizing (G:=L)
    let Z := centralizer (D : Set L)
    by_cases sc : ∀ z ∈ Z, Scalar L.subtype z
    · exact scalar_case p fit L.subtype_injective two cover sc
    push Not at sc
    obtain ⟨d,hd,ns⟩ := sc
    have : IsMulCommutative Z := le_centralizer_iff_isMulCommutative.mp
      (centralizer_le (SetLike.coe_subset_coe.mpr cover))
    obtain ⟨H,lo,U,ne,le,h,sub⟩ := reduce irr (⟨d,hd⟩ : Z) ns
    have nz : 0 < finrank F U := one_le_finrank_iff.mpr ne
    have : Nontrivial U := finrank_pos_iff.mp nz
    obtain ⟨lt,le',bud⟩ := lift_budget lo nz le
    let f := onSpace _ h
    have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
    have : Group.IsSolvable f.range :=
      Group.isSolvable_of_surjective f.rangeRestrict_surjective
    have act := ih _ lt ((Nat.cast_le.mpr lt.le).trans fit) f.range (range_irreducible sub) rfl
    have perm := Primitive.subgroup p ((Nat.cast_le.mpr le').trans fit) H le_rfl
    have k := combine irr ne h perm (image_kernel f act)
    rw [L.subtype.ker_eq_bot_iff.mpr L.subtype_injective] at k
    exact later (bot_unique k) bud

theorem linear [Finite G] [Group.IsSolvable G] [FiniteDimensional K V]
    [Nontrivial V] [IsAlgClosed K] (p : Prior x)
    (fit : (finrank K V:ℝ) ≤ 1+2*x)
    {ρ : G →* (V ≃ₗ[K] V)} (irr : Irreducible ρ) :
    Subgroup.derivedSeries G (Length.phase x) ≤ ρ.ker := by
  have : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  have : Group.IsSolvable ρ.range :=
    Group.isSolvable_of_surjective ρ.rangeRestrict_surjective
  have k := subgroup p _ fit ρ.range (range_irreducible irr) rfl
  exact image_kernel ρ (later k (Length.phase_fit finrank_pos fit))

end BabaiDiameter.Eigen
