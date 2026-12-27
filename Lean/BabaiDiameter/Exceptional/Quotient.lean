import BabaiDiameter.Uniform.Bounds

/-! The index of the inner automorphisms from an explicit quotient. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

theorem quotient {A : Type*} [Group A] (θ : MulAut G →* A)
    (onto : Function.Surjective θ) (ker : θ.ker = inn G) :
    (inn G).index = Nat.card A := by
  rw [← ker,Subgroup.index_ker,MonoidHom.range_eq_top.mpr onto,Subgroup.card_top]

theorem cyclic {m : ℕ} [NeZero m]
    (θ : MulAut G →* Multiplicative (ZMod m))
    (onto : Function.Surjective θ) (ker : θ.ker = inn G) :
    (inn G).index = m := by
  rw [quotient θ onto ker,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]

end BabaiDiameter.Exceptional
