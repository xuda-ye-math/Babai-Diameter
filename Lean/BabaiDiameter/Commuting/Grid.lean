import BabaiDiameter.Commuting.Small

/-! A finite grid for entries on the unit circle. -/
set_option autoImplicit false
namespace BabaiDiameter.Commuting
open Matrix Diagonal Blocks Finset
open scoped ComplexOrder ComplexConjugate commutatorElement
open Real (log log_le_log log_nonneg log_mul log_pow log_le_sub_one_of_pos)
variable {I J G : Type*} [Fintype I] [DecidableEq I] [Group G]
  {Y s τ : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {ρ U : Matrix I I ℂ} {L : Subgroup G} {A : Finset G} {d : G → I → ℂ} {x y : G}

abbrev Scale := Fin 3000000

noncomputable def quant (a : ℝ) (h : |a| ≤ 1) : Scale :=
  ⟨⌊10^6*(a+1)⌋₊,(Nat.floor_lt (by linarith only [(abs_le.mp h).1])).mpr
    (by norm_num; linarith only [(abs_le.mp h).2])⟩

theorem quant_close {a b : ℝ} {p : |a| ≤ 1} {q : |b| ≤ 1}
    (e : quant a p = quant b q) : |a-b| ≤ 1/10^6 := by
  have t : ⌊10^6*(a+1)⌋₊ = ⌊10^6*(b+1)⌋₊ := congrArg Fin.val e
  have l := Nat.floor_le (by linarith only [(abs_le.mp p).1] : 0 ≤ 10^6*(a+1))
  have u := Nat.lt_floor_add_one (10^6*(a+1))
  rw [t] at l u
  rw [abs_le]
  constructor
  · linarith only [l,Nat.lt_floor_add_one (10^6*(b+1))]
  · linarith only [u,Nat.floor_le (by linarith only [(abs_le.mp q).1] : 0 ≤ 10^6*(b+1))]

noncomputable def grid (z : ℂ) (h : ‖z‖ = 1) : Scale × Scale :=
  (quant z.re ((Complex.abs_re_le_norm z).trans h.le),
   quant z.im ((Complex.abs_im_le_norm z).trans h.le))

theorem grid_close {z w : ℂ} {p : ‖z‖ = 1} {q : ‖w‖ = 1}
    (e : grid z p = grid w q) : ‖z-w‖ ≤ 2/10^6 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im]
  unfold grid at e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact (add_le_add (quant_close a) (quant_close b)).trans
    (by norm_num)

end BabaiDiameter.Commuting
