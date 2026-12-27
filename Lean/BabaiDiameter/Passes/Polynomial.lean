import BabaiDiameter.Passes.Twice

/-! Closure of polynomial length budgets under the operations in the two passes. -/
set_option autoImplicit false
namespace BabaiDiameter.Passes
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}
universe u

def Poly (f : ℝ → ℝ) : Prop :=
  ∃ a : ℕ, ∀ X : ℝ, 10^20 ≤ X → 0 ≤ f X ∧ f X ≤ X^a

namespace Poly

variable {f g : ℝ → ℝ}

theorem const (c : ℝ) (p : 0 ≤ c) (l : c ≤ 10^20) : Poly (fun _ => c) :=
  ⟨1,fun _ h => ⟨p,by rw [pow_one]; exact l.trans h⟩⟩

theorem self : Poly (fun X => X) :=
  ⟨1,fun _ h => ⟨by linarith,by rw [pow_one]⟩⟩

theorem mul (a : Poly f) (b : Poly g) : Poly (fun X => f X * g X) := by
  obtain ⟨m,k⟩ := a
  obtain ⟨n,l⟩ := b
  refine ⟨m+n,fun X h => ?_⟩
  obtain ⟨p,u⟩ := k X h
  obtain ⟨q,v⟩ := l X h
  exact ⟨mul_nonneg p q,by rw [pow_add]; exact mul_le_mul u v q (p.trans u)⟩

theorem add (a : Poly f) (b : Poly g) : Poly (fun X => f X + g X) := by
  obtain ⟨m,k⟩ := a
  obtain ⟨n,l⟩ := b
  refine ⟨max m n + 1,fun X h => ?_⟩
  obtain ⟨p,u⟩ := k X h
  obtain ⟨q,v⟩ := l X h
  have t : 1 ≤ X := by linarith
  refine ⟨add_nonneg p q,?_⟩
  rw [pow_succ']
  have r := u.trans (pow_le_pow_right₀ t (le_max_left _ n))
  have s := v.trans (pow_le_pow_right₀ t (le_max_right m _))
  linarith only [r,s,mul_le_mul_of_nonneg_right (by linarith : 2 ≤ X)
    (by positivity : 0 ≤ X^max m n)]

theorem pow (a : Poly f) (n : ℕ) : Poly (fun X => f X ^ n) := by
  obtain ⟨m,k⟩ := a
  exact ⟨m*n,fun X h => ⟨pow_nonneg (k X h).1 _,
    by rw [pow_mul]; exact pow_le_pow_left₀ (k X h).1 (k X h).2 n⟩⟩

theorem six : Poly (fun X => 6*X) := (const _ (by norm_num) (by norm_num)).mul self
theorem sixty_four : Poly (fun X => 64*X^3) :=
  (const _ (by norm_num) (by norm_num)).mul (self.pow 3)

theorem inner (r : Poly f) (z : Poly g) : Poly (fun X => price X (f X) (g X)) :=
  six.add (sixty_four.mul (z.mul (sixty_four.mul r)))

theorem cost (r : Poly f) (z : Poly g) :
    Poly (fun X => InnerKernel.fee X (f X) (g X) (g X)) :=
  (const 3 (by norm_num) (by norm_num)).mul
    ((((const 40000 (by norm_num) (by norm_num)).mul (self.pow 7)).mul z).mul (inner r z))

theorem charge (r : Poly f) : Poly (fun X => bill X (f X)) :=
  ((self.pow (10^7)).mul (r.add six)).add (six.mul r)

theorem pass (r : Poly f) (z : Poly g) :
    Poly (fun X => step X (g X) (f X)) :=
  (((const 2 (by norm_num) (by norm_num)).mul self).pow 14).mul
    (six.mul (charge (cost r z)))

theorem base (a : ℕ) : Poly (fun X => radius X (X^a)) :=
  inner (pass (pass six (self.pow a)) (self.pow a)) (self.pow a)

end Poly

end BabaiDiameter.Passes
