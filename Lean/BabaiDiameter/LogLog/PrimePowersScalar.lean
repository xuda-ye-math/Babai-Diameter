import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! Scalar kernels of linear representations of finite prime power groups.
A central element in the projective image acts on the original space
by an operator whose conjugates are scalar multiples of itself. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.PrimePowers
open Module Subgroup

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
  (ρ : G →* End K V)

theorem cancel (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]

theorem injective (g : G) : Function.Injective (ρ g) :=
  Function.LeftInverse.injective (g := ρ g⁻¹) (fun v => by simpa using cancel ρ g⁻¹ v)

def scalar : Subgroup G where
  carrier := {g | ∃ c : Kˣ, ∀ v : V, ρ g v = (c : K) • v}
  one_mem' := ⟨1,fun v => by rw [map_one,one_apply_eq_self,Units.val_one,one_smul]⟩
  mul_mem' := by
    rintro g h ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c*d,fun v => by rw [map_mul,mul_apply_eq_comp,hc,hd,Units.val_mul,mul_smul]⟩
  inv_mem' := by
    rintro g ⟨c,hc⟩
    refine ⟨c⁻¹,fun v => ?_⟩
    apply injective ρ g
    rw [cancel,hc,← mul_smul,Units.mul_inv,one_smul]

instance scalar_normal : (scalar ρ).Normal := by
  constructor
  rintro g ⟨c,hc⟩ x
  refine ⟨c,fun v => ?_⟩
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hc,map_smul,cancel]

theorem commute_of_scalar {x : G} (hx : x ∈ scalar ρ) (y : G) :
    Commute (ρ x) (ρ y) := by
  obtain ⟨c,hc⟩ := hx
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,hc,hc,map_smul]

theorem scalar_factor {x g : G} (hx : x*g*(g*x)⁻¹ ∈ scalar ρ) :
    ∃ c : Kˣ, ∀ v : V, ρ x (ρ g v) = (c : K) • ρ g (ρ x v) := by
  obtain ⟨c,hc⟩ := hx
  refine ⟨c,fun v => ?_⟩
  have h := hc (ρ (g*x) v)
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right,map_mul,map_mul,
    mul_apply_eq_comp,mul_apply_eq_comp] at h
  exact h

theorem factor_unique [Nontrivial V] {x g : G} {a b : Kˣ}
    (ha : ∀ v : V, ρ x (ρ g v) = (a : K) • ρ g (ρ x v))
    (hb : ∀ v : V, ρ x (ρ g v) = (b : K) • ρ g (ρ x v)) : a = b := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  apply Units.ext
  have ne : ρ g (ρ x v) ≠ 0 := by
    intro he
    rw [← map_zero (ρ g)] at he
    have he' := injective ρ g he
    rw [← map_zero (ρ x)] at he'
    exact hv (injective ρ x he')
  exact smul_left_injective K ne ((ha v).symm.trans (hb v))

theorem projective_twist [Nontrivial V] [Finite G] {p : ℕ} [Fact p.Prime]
    (pg : IsPGroup p G) (h : scalar ρ ≠ ⊤) :
    ∃ (x : G) (χ : G →* Kˣ), x ∉ scalar ρ ∧
      ∀ g v, ρ x (ρ g v) = (χ g : K) • ρ g (ρ x v) := by
  let Z := scalar ρ
  have : Nontrivial (G ⧸ Z) := QuotientGroup.nontrivial_iff.mpr h
  have := (pg.to_quotient Z).center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1 : center (G ⧸ Z))
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective Z (z : G ⧸ Z)
  have out : x ∉ scalar ρ := by
    intro hin
    apply hz
    apply Subtype.ext
    rw [← hx]
    exact (QuotientGroup.eq_one_iff x).mpr hin
  have inZ (g : G) : x*g*(g*x)⁻¹ ∈ scalar ρ := by
    apply (QuotientGroup.eq_one_iff (N:=Z) _).mp
    change QuotientGroup.mk' Z _ = 1
    rw [map_mul,map_mul,map_inv,map_mul,hx,mem_center_iff.mp z.property, mul_inv_cancel]
  choose c hc using fun g => scalar_factor ρ (inZ g)
  have one : c 1 = 1 := factor_unique ρ (hc 1) (by simp)
  have mul (g h : G) : c (g*h) = c g * c h := by
    apply factor_unique ρ (hc (g*h))
    intro v
    rw [map_mul,mul_apply_eq_comp,hc g,hc h,map_smul,Units.val_mul,mul_smul,
      mul_apply_eq_comp]
  exact ⟨x,⟨⟨c,one⟩,mul⟩,out,hc⟩

end BabaiDiameter.LogLog.PrimePowers
