import BabaiDiameter.LowDegree.Tests

/-! Recording a coset per test gives a lower bound on the size of a conjugacy class. -/
set_option autoImplicit false
namespace BabaiDiameter.LowDegree
open Module OrbitSize Submodule ClassSize
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G H K I : Type*} [Group G] [Group H] [Field K] [Fintype I] [DecidableEq I]
  {π : H →* G} {ρ : H →* Matrix I I K} {x z : G} {m r : ℕ}

variable [Fintype G]

theorem Tests.index (t : Tests z r) : Nat.card G ≤ (cen z).index ^ r := by
  classical
  obtain ⟨m,le,f,test⟩ := t
  let c : G → Fin m → G ⧸ cen z := fun g i => ↑(g * f i)
  have inj : Function.Injective c := by
    intro a b h
    apply inv_mul_eq_one.mp
    apply test
    intro i
    have e : (a * f i)⁻¹ * (b * f i) ∈ cen z := QuotientGroup.eq.mp (congrFun h i)
    have q := (mem_cen.mp e).map (MulAut.conj (f i))
    rwa [MulAut.conj_apply _ ((a*f i)⁻¹*(b*f i)),mul_inv_rev,← mul_assoc,
      mul_inv_cancel_left,← mul_assoc,mul_inv_cancel_right] at q
  have sz := Nat.card_le_card_of_injective c inj
  rw [Nat.card_fun,Nat.card_fin,← Subgroup.index_eq_card] at sz
  exact sz.trans (Nat.pow_le_pow_right Subgroup.index_pos le)

theorem Tests.drop (t : Tests z r) : log (Nat.card G) ≤ r * log (cen z).index := by
  have le := log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr t.index)
  rwa [Nat.cast_pow,log_pow] at le

theorem Tests.large (t : Tests z r) (small : (r:ℝ) ≤ 2^100) : LargeClass z := by
  apply ClassSize.centralizer
  rw [div_le_iff₀' (by positivity : (0:ℝ)<2^100)]
  exact t.drop.trans (mul_le_mul_of_nonneg_right small
    (log_nonneg (Nat.one_le_cast.mpr Subgroup.index_pos)))

end BabaiDiameter.LowDegree
