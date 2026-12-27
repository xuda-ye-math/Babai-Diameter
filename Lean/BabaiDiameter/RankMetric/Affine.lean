import BabaiDiameter.RankMetric.Line
import BabaiDiameter.RankMetric.Characters

/-! If the conjugates stay too close to a fixed plane in the rank metric,
their unique approximations give an affine action. -/
set_option autoImplicit false
namespace BabaiDiameter.RankMetric
open Module
variable {H K V G : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]
  {ρ : H →* (V ≃ₗ[K] V)} {A : End K V} {R : ℝ} {a b : H → K}
  (sep : Apart A R) (close : ∀ g, rk (twist ρ g A - line A (a g) (b g)) < R)
  (rp : 0 < R)
include sep close rp

theorem exact_at {g : H} (fix : twist ρ g A = A) : a g = 0 ∧ b g = 1 := by
  have le := close g
  rw [fix,swap] at le
  apply sep.equal
  rw [show line A 0 1 = A by rw [line,zero_smul,one_smul,zero_add]]
  linarith only [le,rp]

variable [FiniteDimensional K V]

theorem compose (g h : H) : a (g*h) = a h + b h*a g ∧ b (g*h) = b h*b g := by
  let D := line A (a h) (b h)
  let F := line A (a h+b h*a g) (b h*b g)
  have e : twist ρ g D - F = b h • (twist ρ g A - line A (a g) (b g)) := by
    unfold D F line
    rw [twist_sum,twist_scale,twist_one,twist_scale,smul_sub,smul_add,smul_smul,
      smul_smul,add_smul]
    abel
  have lh : rk (twist ρ (g*h) A - twist ρ g D) < R := by
    rw [twist_mul,rk_diff]
    exact close h
  have lg : rk (twist ρ g D - F) < R := by
    rw [e]
    exact lt_of_le_of_lt (scale_le _ _) (close g)
  have le := triangle (twist ρ (g*h) A) (twist ρ g D) F
  apply sep.equal
  have first := close (g*h)
  rw [swap] at first
  apply (triangle _ (twist ρ (g*h) A) F).trans_lt
  linarith only [first,le,lg,lh,rp]

theorem trivial_action [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
    {p : H →* G} (onto : Function.Surjective p) (fix : ∀ h ∈ p.ker, twist ρ h A = A) :
    ∀ g, a g = 0 ∧ b g = 1 := by
  have base (g : H) (hg : g ∈ p.ker) := exact_at sep close rp (fix g hg)
  let χ : H →* K :=
    { toFun := b
      map_one' := (base 1 (one_mem _)).2
      map_mul' := fun g h => (compose sep close rp g h).2.trans (mul_comm _ _) }
  have one (g : H) : b g = 1 := no_character na onto χ
    (fun x hx => MonoidHom.mem_ker.mpr (base x hx).2) g
  have sum (g h : H) : a (g*h) = a g + a h := by
    rw [(compose sep close rp g h).1,one,one_mul,add_comm]
  exact fun g => ⟨no_additive na onto a sum (fun x hx => (base x hx).1) g,one g⟩

end BabaiDiameter.RankMetric
