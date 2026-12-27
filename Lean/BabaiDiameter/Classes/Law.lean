import BabaiDiameter.Classes.Gap

/-! Convolving a single conjugacy class for quadratically many steps gives full support. -/
set_option autoImplicit false
namespace BabaiDiameter.Classes
open Matrix Finset Moments UnitaryRep Width
open scoped commutatorElement ComplexConjugate
open Real (log log_nonneg log_mul log_pow log_le_log log_lt_log log_le_sub_one_of_pos)
variable {G H P I : Type*} [Group G] [Group H] [Group P] [Fintype I] [DecidableEq I]
  {ρ : UnitaryRep G I} {x y z : G} {X s : ℝ} {A B : Matrix I I ℂ}

variable [Fintype G]

noncomputable def orbital (x : G) := (unif G).map (fun g => g*x*g⁻¹)

theorem central (x : G) : Central (orbital x) := by
  intro g f
  rw [orbital,cx_map,cx_map,Width.uniform,Width.uniform]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun y => by
    change f _ = f (g*y*x*(g*y)⁻¹)
    congr 1
    group)

theorem rate (big : 1 ≤ X) : 0 < 1-1/(16*X) := by
  have p := zero_lt_one.trans_le big
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  linarith

theorem beats (size : log (Nat.card G) ≤ X) (big : 1 ≤ X) :
    (1 - 1/(16*X)) ^ ⌈32*X^2⌉₊ < 1/(Fintype.card G:ℝ) := by
  have a := rate big
  have p := zero_lt_one.trans_le big
  rw [Nat.card_eq_fintype_card] at size
  rw [one_div (Fintype.card G:ℝ),← Real.log_lt_log_iff (by positivity) (by positivity),
    log_pow,Real.log_inv]
  have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos a)
    (Nat.cast_nonneg (α:=ℝ) ⌈32*X^2⌉₊)
  have c := (le_div_iff₀ (show (0:ℝ) < 16*X by positivity)).mpr
    (show 2*X*(16*X) ≤ ⌈32*X^2⌉₊ by linarith only [Nat.le_ceil (32*X^2)])
  rw [div_eq_mul_one_div] at c
  linarith only [l,c,p,size]

theorem mixing [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
    (size : log (Nat.card G) ≤ X) (big : 1 ≤ X) (n : x ≠ 1) :
    Mix (orbital x) (1-1/(16*X)) := by
  refine ⟨central x,(rate big).le,fun d ρ irr act =>
    ⟨_,scalar ρ irr (central x),?_⟩⟩
  rw [orbital,cx_map]
  simp_rw [ρ.character_conj,cx_const]
  exact gap na size irr act n big

end BabaiDiameter.Classes
