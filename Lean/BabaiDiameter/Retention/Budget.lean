import BabaiDiameter.Retention.Join

/-! A fixed polynomial allowance for successive refinements of a block system. -/
set_option autoImplicit false
namespace BabaiDiameter.Retention
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}

variable {a b R : ℝ}

noncomputable def cost (X R a s : ℝ) := a^14 * (6*X*(R*s))

theorem cost_ge (big : 1 ≤ X) (large : 1 ≤ R) (lo : 1 ≤ a) (sn : 0 ≤ s) :
    s ≤ cost X R a s := by
  unfold cost
  exact (le_mul_of_one_le_left sn large).trans
    ((le_mul_of_one_le_left (by positivity : 0 ≤ R*s) (by linarith : 1 ≤ 6*X)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ lo)))

theorem budget (big : 1 ≤ X) (large : 1 ≤ R) (lo : 1 ≤ a) (hi : 2 ≤ b) (sn : 0 ≤ s) :
    ∃ r : ℝ, R*s ≤ r ∧ overhead (R*s) X ≤ r ∧
      overhead (3*(b*s)) X + (2*cost X R a (3*(b*s))+2*(R*s)) ≤ r ∧
      overhead s X + 64*b^3*(2*(b*s)+r) ≤ cost X R (a*b) s := by
  let L := cost X R a s
  have a1 : 1 ≤ a^14 := one_le_pow₀ lo
  have c : 6*X*(R*s) ≤ L := le_mul_of_one_le_left (by positivity) a1
  have u : R*s ≤ L :=
    (le_mul_of_one_le_left (by positivity : 0 ≤ R*s) (by linarith : 1 ≤ 6*X)).trans c
  have f := le_mul_of_one_le_left sn large
  have l := f.trans u
  have bn : 0 ≤ b := by linarith
  have ln := sn.trans l
  have v : L ≤ b*L := le_mul_of_one_le_left ln (by linarith)
  have bs := mul_le_mul_of_nonneg_left l bn
  have k : 6*X*s ≤ L := (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 6*X)).trans c
  refine ⟨12*b*L,by linarith only [u,v,ln],?_,?_,?_⟩
  · exact (overhead_le (by positivity) big).trans (c.trans (by linarith only [v,ln]))
  · have e : cost X R a (3*(b*s)) = 3*b*L := by unfold L cost; ring
    rw [e]
    linarith only [v,u,ln,overhead_le (by positivity : 0 ≤ 3*(b*s)) big,
      mul_le_mul_of_nonneg_left k bn]
  have z : 1024 ≤ b^10 := by
    exact le_trans (by norm_num : (1024 : ℝ) ≤ 2^10) (pow_le_pow_left₀ (by norm_num) hi _)
  have z' : L ≤ b^4*L := le_mul_of_one_le_left ln (one_le_pow₀ (by linarith))
  rw [show cost X R (a*b) s = b^10*(b^4*L) by unfold L cost; ring]
  linarith only [overhead_le sn big,k,z',ln,mul_le_mul_of_nonneg_left bs
    (by positivity : 0 ≤ b^3),mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ b^4*L)]

end BabaiDiameter.Retention
