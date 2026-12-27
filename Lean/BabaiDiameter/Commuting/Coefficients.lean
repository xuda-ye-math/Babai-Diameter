import BabaiDiameter.Commuting.Difference

/-! Counting short commuting elements with small coefficients. -/
set_option autoImplicit false
namespace BabaiDiameter.Commuting
open Matrix Diagonal Blocks Finset
open scoped ComplexOrder ComplexConjugate commutatorElement
open Real (log log_le_log log_nonneg log_mul log_pow log_le_sub_one_of_pos)
variable {I J G : Type*} [Fintype I] [DecidableEq I] [Group G]
  {Y s τ : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {ρ U : Matrix I I ℂ} {L : Subgroup G} {A : Finset G} {d : G → I → ℂ} {x y : G}

theorem with_state (h : Spectra V s Y L M d) (p : Small V s Y M τ)
    (lo : 0 ≤ τ) (hi : τ ≤ 1/20) (a : A.Nonempty)
    (sub : ∀ x ∈ A, x ∈ L) (short : ∀ x ∈ A, Within V s Y 120 x) :
    log A.card ≤ 300*(1+Fintype.card I*τ^2)*log Y := by
  classical
  obtain ⟨ρ,r,pay⟩ := p
  have : Nonempty A := a.to_subtype
  let w := fun x : A => d x
  have t := h.toChart
  have y : 10 ≤ Y := by linarith only [t.large]
  have z := positive t.one 300
  have e := (tiny_one t.one (by decide : 0 < 300)).trans
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 20) (by linarith only [t.large]))
  have bound (x y : A) (n : x ≠ y) : ‖gram ρ w x y‖ ≤ τ + tiny Y 300 :=
    off (x:=x.val) (y:=y.val) h (sub _ x.2) (short _ x.2) (sub _ y.2) (short _ y.2) r pay
      (fun u => n (Subtype.ext u))
  have card := Tensor.cardinality (hermitian r w) (diag r (w:=w) (fun x => h.phase x)) bound
    (a:=fun x i => ρ i i * star (w x i)) (b:=w) (factor ρ w) (by positivity)
    (by linarith only [e,hi]) y h.size
  rw [Fintype.card_coe] at card
  apply card.trans
  apply mul_le_mul_of_nonneg_right _ (log_nonneg t.one)
  have small : (Fintype.card I:ℝ) * tiny Y 300 ^ 2 ≤ 1 := by
    rw [tiny_sq]
    exact (absorb t.one t.size (show 0 < 300+300 by decide)).trans
      (by rw [tiny,pow_zero,div_one])
  nlinarith only [small,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)) (sq_nonneg τ),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)) (sq_nonneg (τ-tiny Y 300))]

theorem small_count (h : Chart V s Y M) (p : Small V s Y M τ)
    (lo : 0 ≤ τ) (hi : τ ≤ 1/20) (a : A.Nonempty)
    (sub : ∀ x ∈ A, x ∈ L) (short : ∀ x ∈ A, Within V s Y 120 x)
    (comm : ∀ x ∈ L, ∀ y ∈ L, x*y=y*x) :
    log A.card ≤ 300*(1+Fintype.card I*τ^2)*log Y := by
  obtain ⟨U,u,d,f⟩ := h.diagonalize L comm
  exact with_state f (p.basis u) lo hi a sub short

end BabaiDiameter.Commuting
