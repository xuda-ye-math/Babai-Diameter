import BabaiDiameter.Diagonal.Commuting
import BabaiDiameter.Length.Scale
import BabaiDiameter.Correction.Faithful

/-! Quantitative local hypotheses and word radii for both finite actions. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement

abbrev Within (V : BallSystem G) (s Y : ℝ) (n : ℕ) (x : G) := x ∈ V.sets (s*Y^n)

structure Chart (V : BallSystem G) (s Y : ℝ) (M : G → Matrix I I ℂ) : Prop where
  large : 10^10 ≤ Y
  start : 0 ≤ s
  size : (Fintype.card I:ℝ) ≤ Y
  model : LocalModel (V.sets (s*Y^300)) (tiny Y 1000) M
  sep : Separated (V.sets (s*Y^300)) (1/20000) M

namespace Chart
variable (h : Chart V s Y M)
include h

theorem one : 1 ≤ Y := by linarith only [h.large]
theorem two : 2 ≤ Y := by linarith only [h.large]
theorem Ypos : 0 < Y := zero_lt_one.trans_le h.one
theorem nn (n : ℕ) : 0 ≤ s*Y^n := mul_nonneg h.start (pow_nonneg h.Ypos.le _)

theorem cost (le : m < n) : 4*(s*Y^m) ≤ s*Y^n := by
  have t : 4*Y^m ≤ Y^n := by
    apply le_trans _ (pow_le_pow_right₀ h.one le)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith only [h.large]) (pow_nonneg h.Ypos.le _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left t h.start

theorem mono (u : Within V s Y m x) (le : m ≤ n) : Within V s Y n x :=
  V.mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one le) h.start) u

theorem id (n : ℕ) : Within V s Y n 1 := V.one (h.nn _)

theorem mul (u : Within V s Y m x) (v : Within V s Y n y)
    (p : m < l) (q : n < l) : Within V s Y l (x*y) :=
  V.mono (by linarith only [h.cost p,h.cost q,h.nn m,h.nn n]) (V.mul (h.nn m) (h.nn n) u v)

theorem conj (u : Within V s Y m x) (v : Within V s Y n y)
    (p : m < l) (q : n < l) : Within V s Y l (x*y*x⁻¹) :=
  V.mono (by linarith only [h.cost p,h.cost q,h.nn m,h.nn n]) (V.conjugate (h.nn m) (h.nn n) u v)

theorem bracket (u : Within V s Y m x) (v : Within V s Y n y)
    (p : m < l) (q : n < l) : Within V s Y l ⁅x,y⁆ :=
  V.mono (by linarith only [h.cost p,h.cost q]) (V.commutator (h.nn m) (h.nn n) u v)

theorem unit (u : Within V s Y m x) (le : m ≤ 300) :
    M x ∈ unitaryGroup I ℂ := h.model.unitary x (h.mono u le)

theorem approx (u : Within V s Y m x) (v : Within V s Y n y)
    (p : m < 300) (q : n < 300) : (M (x*y) - M x*M y).opNorm ≤ tiny Y 1000 :=
  h.model.approx _ (h.mono u p.le) _ (h.mono v q.le) (h.mul u v p q)

end Chart

end BabaiDiameter.Blocks
