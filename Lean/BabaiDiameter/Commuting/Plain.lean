import BabaiDiameter.Commuting.Grid
import BabaiDiameter.Commuting.Difference

/-! Packing short commuting elements without a coefficient hypothesis. -/
set_option autoImplicit false
namespace BabaiDiameter.Commuting
open Matrix Diagonal Blocks Finset
open scoped ComplexOrder ComplexConjugate commutatorElement
open Real (log log_le_log log_nonneg log_mul log_pow log_le_sub_one_of_pos)
variable {I J G : Type*} [Fintype I] [DecidableEq I] [Group G]
  {Y s τ : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {ρ U : Matrix I I ℂ} {L : Subgroup G} {A : Finset G} {d : G → I → ℂ} {x y : G}

theorem separate (h : Spectra V s Y L M d) (p : x ∈ L) (m : Within V s Y 120 x)
    (q : y ∈ L) (n : Within V s Y 120 y)
    (grid_eq : ∀ i, grid (d x i) (h.phase x i) = grid (d y i) (h.phase y i)) : x = y := by
  have t := h.toChart
  by_contra ne
  have lo := t.sep _ (t.mul (V.inv m) n (by decide) (by decide))
    (fun e => ne (inv_mul_eq_one.mp e)) 1 norm_one
  rw [one_smul] at lo
  have u := diag_unit.mpr (h.phase x)
  have a : ((diagonal (d x))ᴴ * diagonal (d y) - 1).opNorm ≤ 2/10^6 := by
    conv_lhs => rhs; rw [← show (diagonal (d x))ᴴ * diagonal (d x) = 1 from u.1]
    rw [← Matrix.mul_sub,opNorm_unitary_mul (show (diagonal (d x))ᴴ ∈ unitaryGroup I ℂ
      from Unitary.star_mem u),diagonal_sub]
    exact opNorm_diagonal_le (by norm_num) (fun i => grid_close (grid_eq i).symm)
  have b := difference h p m q n
  rw [opNorm_sub_comm] at b
  have c := lo.trans ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add b a))
  have l := (tiny_one t.one (by decide : 0 < 300)).trans
    (one_div_le_one_div_of_le (by norm_num) t.large)
  linarith only [l,c]

omit [Fintype I] [DecidableEq I] [Group G] in
theorem injection_cost {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {f : A → α → β × β} (a : A.Nonempty)
    (inj : Function.Injective f) (size : Fintype.card β = 3000000) :
    log A.card ≤ 10^14*Fintype.card α := by
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,size] at b
  apply (log_le_log (by exact_mod_cast card_pos.mpr a) (Nat.cast_le.mpr b)).trans
  rw [Nat.cast_pow,log_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos (by positivity)).trans
    (by norm_num)) (by positivity)

theorem plain (h : Chart V s Y M) (a : A.Nonempty)
    (sub : ∀ x ∈ A, x ∈ L) (short : ∀ x ∈ A, Within V s Y 120 x)
    (comm : ∀ x ∈ L, ∀ y ∈ L, x*y=y*x) : log A.card ≤ 10^14*Fintype.card I := by
  classical
  obtain ⟨U,u,d,f⟩ := h.diagonalize L comm
  let g := fun (x : A) (i : I) => grid (d x i) (f.phase x i)
  have inj : Function.Injective g := fun x y e => Subtype.ext
    (separate f (sub _ x.2) (short _ x.2) (sub _ y.2) (short _ y.2) (congrFun e))
  exact injection_cost a inj (Fintype.card_fin _)

end BabaiDiameter.Commuting
