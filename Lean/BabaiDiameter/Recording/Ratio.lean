import BabaiDiameter.Recording.Selection

/-! The ratio of vertices to edges converts the entropy estimate to the required saving. -/
set_option autoImplicit false
namespace BabaiDiameter.Recording
open Finset Vtlean.NonVN Real
variable {A E B : Type*} [Fintype A] [Fintype E] [Fintype B] [Nonempty A]

theorem ratio {n a c m : ℝ} (pn : 0 < n) (na : 0 ≤ a) (nc : 0 ≤ c)
    (small : m ≤ n/1000) (h : n*a ≤ (2/3)*n*c + n + m*a) :
    a ≤ 3/4*c + 2 := by
  apply le_of_mul_le_mul_left _ pn
  linarith only [pn,h,mul_le_mul_of_nonneg_right small na,mul_nonneg pn.le nc]

theorem saving [DecidableEq E] [Nonempty E] [Nonempty B] {J : Type*} [Fintype J] [DecidableEq J]
    (eq : 3*Fintype.card J = 2*Fintype.card E) (f : (E → A) → J → B)
    (m : (E → A) → E → Prop)
    (recover : ∀ x y, f x = f y → ∀ i, ¬ m x i → ¬ m y i → x i = y i)
    (small : (unif (E → A)).ex (count m) ≤ Fintype.card E / 1000) :
    log (Fintype.card A) ≤ 3/4*log (Fintype.card B) + 2 := by
  have h := entropy f m recover
  rw [Fintype.card_fun,Nat.cast_pow,log_pow] at h
  have h' : (3:ℝ)*Fintype.card J = 2*Fintype.card E := by exact_mod_cast eq
  rw [show (Fintype.card J:ℝ) = 2/3*(Fintype.card E:ℝ) by linarith only [h']] at h
  exact ratio (by positivity) (log_nonneg (by exact_mod_cast Fintype.card_pos (α:=A)))
    (log_nonneg (by exact_mod_cast Fintype.card_pos (α:=B))) small h


end BabaiDiameter.Recording
