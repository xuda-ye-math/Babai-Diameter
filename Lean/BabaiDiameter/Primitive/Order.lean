import BabaiDiameter.Primitive.Records

/-! Logarithmic order of a primitive soluble permutation group. -/
set_option autoImplicit false
namespace BabaiDiameter.Primitive
open Real Subgroup Layers Length
open scoped commutatorElement
variable {G : Type*} [Group G] {H D : Subgroup G}

variable [Finite G] [Group.IsSolvable G]
omit [Group.IsSolvable G] in
theorem two_index (h : H ≠ ⊤) : 2 ≤ H.index := by
  have e := mt Subgroup.index_eq_one.mp h
  have a : 0 < H.index := Subgroup.index_pos
  omega

theorem order (h : H ≠ ⊤) (maximal : ∀ D : Subgroup G, H < D → D = ⊤) :
    log (Nat.card (G ⧸ H.normalCore)) ≤ 10*log H.index^2 := by
  obtain ⟨A,n,gen,ab⟩ := descent h maximal
  let B := A.map (QuotientGroup.mk' H.normalCore)
  have lo := Length.two (two_index h)
  have inc : log (Nat.card B) ≤ log H.index :=
    log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (regular gen ab))
  have le := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (records gen))
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr (Subgroup.index_pos.ne'))
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at le
  have a := pow_le_pow_left₀ (card_log B) inc 2
  linarith only [le,automorphisms B,a,lo,
    mul_le_mul_of_nonneg_right lo (by linarith only [lo] : 0 ≤ log H.index)]

theorem maximal {x : ℝ} (p : Prior x) (h : H ≠ ⊤) (fit : (H.index:ℝ) ≤ 1+2*x)
    (maximal : ∀ D : Subgroup G, H < D → D = ⊤) :
    Subgroup.derivedSeries G (Length.allowance H.index) ≤ H := by
  obtain ⟨i,e,low⟩ := p.small (two_index h) fit (order h maximal)
  have k := later e (show i ≤ Length.allowance H.index by omega)
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective H.normalCore),
    Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk'] at k
  exact k.trans H.normalCore_le


end BabaiDiameter.Primitive
