import BabaiDiameter.Basic

/-! Triviality of abelian images that descend through a nonabelian simple quotient. -/
set_option autoImplicit false
namespace BabaiDiameter.RankMetric
variable {H G M : Type*} [Group H] [Group G] [IsSimpleGroup G] [CommMonoid M]
  {p : H →* G}

theorem no_character (na : ¬ IsMulCommutative G) (onto : Function.Surjective p)
    (f : H →* M) (ker : p.ker ≤ f.ker) (h : H) : f h = 1 := by
  let e := QuotientGroup.quotientKerEquivOfSurjective p onto
  let u := QuotientGroup.lift _ f ker
  let v := u.comp e.symm.toMonoidHom
  have all : v.ker = ⊤ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal v.ker).resolve_left
    intro bot
    have inj := v.ker_eq_bot_iff.mp bot
    exact na ⟨⟨fun x y => inj (by rw [map_mul,map_mul,mul_comm])⟩⟩
  have one : v (e (h : H ⧸ p.ker)) = 1 := MonoidHom.mem_ker.mp (by rw [all]; trivial)
  change u (e.symm (e (h : H ⧸ p.ker))) = 1 at one
  rw [e.symm_apply_apply] at one
  exact one

theorem no_additive {K : Type*} [AddCommMonoid K] (na : ¬ IsMulCommutative G)
    (onto : Function.Surjective p) (a : H → K) (sum : ∀ h g, a (h*g) = a h + a g)
    (ker : ∀ h ∈ p.ker, a h = 0) (h : H) : a h = 0 := by
  let f : H →* Multiplicative K :=
    { toFun := fun g => Multiplicative.ofAdd (a g)
      map_one' := congrArg Multiplicative.ofAdd (ker 1 (one_mem _))
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (sum x y) }
  exact congrArg Multiplicative.toAdd (no_character na onto f
    (fun x hx => MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd (ker x hx))) h)

end BabaiDiameter.RankMetric
