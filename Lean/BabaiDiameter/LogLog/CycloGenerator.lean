import BabaiDiameter.LogLog.CycloScalar

/-! A product of additive logarithms can be tested on positive letters. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo

variable {G R : Type*} [Group G] [Ring R] {S : Set G} {N : G → R}

theorem log_one (add : ∀ g k, N (g*k) = N g + N k) : N 1 = 0 := by
  have h := add 1 1
  rw [one_mul] at h
  exact (add_right_cancel (h.symm.trans (zero_add _).symm))

theorem log_inv (add : ∀ g k, N (g*k) = N g + N k) (g : G) : N g⁻¹ = -N g := by
  have h := add g⁻¹ g
  rw [inv_mul_cancel,log_one add] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem log_pow (add : ∀ g k, N (g*k) = N g + N k) (g : G) (n : ℕ) :
    N (g^n) = n • N g := by
  induction n with
  | zero => rw [pow_zero,zero_smul,log_one add]
  | succ n ih => rw [pow_succ,add,ih,add_smul,one_smul]

theorem generator_factor (gen : Subgroup.closure S = ⊤)
    (add : ∀ g k, N (g*k) = N g + N k) {A B : R} {g : G} (nz : A * N g * B ≠ 0) :
    ∃ s ∈ S, A * N s * B ≠ 0 := by
  by_contra! all
  apply nz
  have mem : g ∈ Subgroup.closure S := by rw [gen]; trivial
  clear nz
  induction mem using Subgroup.closure_induction with
  | mem x hx => exact all x hx
  | one => rw [log_one add,mul_zero,zero_mul]
  | mul x y _ _ hx hy => rw [add,mul_add,add_mul,hx,hy,zero_add]
  | inv x _ hx => rw [log_inv add,mul_neg,neg_mul,hx,neg_zero]

end BabaiDiameter.LogLog.Cyclo
