import BabaiDiameter.Uniform.Compare
import BabaiDiameter.Uniform.LogSize

/-! For bounded rank a single root subgroup suffices to control the representation degree. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

structure Order (G : Type) [Group G] (q f : ℕ) : Prop where
  lower : q ≤ Nat.card G
  upper : Nat.card G ≤ q^248
  automorphisms : (inn G).index ≤ 6*f

theorem order_of_bounds {a : ℕ} (m : ℕ) (hq : 2 ≤ q) (ha : a ≤ 248)
    (eq : Nat.card G = m) (low : q ≤ m) (up : m ≤ q^a) (out : (inn G).index ≤ 6*f) :
    Order G q f := by
  subst m
  exact ⟨low,up.trans (Nat.pow_le_pow_right (by omega) ha),out⟩

theorem Order.estimates [Finite G] (hp : p.Prime) (hf : 1 ≤ f) (h : Order G (p^f) f)
    (g : Growth G 1 (p^f)) : Bounds G 71424 7 := by
  have o : Orders.Outer G 1 f := by
    unfold Orders.Outer
    have := h.automorphisms
    omega
  have s : Orders.Size G 1 (p^f) 0 := by
    have pos : 0 < Nat.card G := Nat.card_pos
    have pp := hp.pos
    constructor
    · rw [pow_one]
      have := h.lower
      omega
    rw [pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨classical_outer hp s o,?_⟩
  intro d hd m
  have c := compare (n:=1) (a:=248) Nat.card_pos (Orders.field hp hf)
    (by simpa only [one_pow,mul_one] using h.upper) (g d hd m)
  norm_num at c ⊢
  exact c

end BabaiDiameter.Exceptional
