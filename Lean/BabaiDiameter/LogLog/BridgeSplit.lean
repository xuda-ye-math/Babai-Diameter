import BabaiDiameter.LogLog.BridgeRotation

/-! Splitting one independent Gaussian increment from a free endpoint.
The same transformation recovers the first increment from an endpoint
and an independent Gaussian bridge fluctuation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

structure Split where
  h : ℝ
  t : ℝ
  r : ℝ
  hp : 0 < h
  tp : 0 < t
  rp : 0 < r
  balance : h^2 + t^2 = r^2

namespace Split

variable {d : ℕ} (c : Split)

def a : ℝ := c.h/c.r
def b : ℝ := c.t/c.r
def w : ℝ := c.a^2
def l : ℝ := c.h*c.b

theorem unit : c.a^2 + c.b^2 = 1 := by
  unfold a b
  rw [div_pow,div_pow,← add_div,c.balance,div_self (pow_pos c.rp 2).ne']

theorem ap : 0 < c.a := div_pos c.hp c.rp
theorem bp : 0 < c.b := div_pos c.tp c.rp
theorem wp : 0 < c.w := pow_pos c.ap _
theorem lp : 0 < c.l := mul_pos c.hp c.bp
theorem le : c.l ≤ c.h := by
  have b : c.b ≤ 1 := by nlinarith only [c.unit,sq_nonneg c.a]
  exact mul_le_of_le_one_right c.hp.le b

theorem ra : c.r*c.a = c.h := mul_div_cancel₀ _ c.rp.ne'
theorem rb : c.r*c.b = c.t := mul_div_cancel₀ _ c.rp.ne'

def middle (x y : E d) : E d := x + c.w • (y-x)

def jump (x : E d) (p : E d × E d) : E d := c.middle x p.1 + c.l • p.2

def walk (x : E d) (p : E d × E d) : E d × E d :=
  ((x+c.h • p.1)+c.t • p.2,c.b • p.1-c.a • p.2)

theorem walk_preserving (x : E d) :
    MeasurePreserving (c.walk x) (standardPair d)
      ((free c.r x).prod (stdGaussian (E d))) := by
  have f : MeasurePreserving (fun z => x + c.r • z) (stdGaussian (E d)) (free c.r x) :=
    ⟨by fun_prop,rfl⟩
  have m := (f.prod (MeasurePreserving.id (stdGaussian (E d)))).comp (preserve_rotation c.unit)
  convert m using 1
  funext ⟨u,v⟩
  change ((x+c.h • u)+c.t • v,c.b • u-c.a • v) =
    (x+c.r • (c.a • u+c.b • v),c.b • u-c.a • v)
  rw [smul_add,smul_smul,smul_smul,c.ra,c.rb,add_assoc]

theorem take_first (x u v : E d) : c.jump x (c.walk x (u,v)) = x+c.h • u := by
  have A : c.w*c.h + c.l*c.b = c.h := by
    unfold w l
    linarith only [congrArg (c.h * ·) c.unit]
  have B : c.w*c.t = c.l*c.a := by
    unfold w l
    rw [← c.rb,← c.ra]
    ring
  dsimp only [jump,walk,middle]
  rw [show x+c.h • u+c.t • v-x = c.h • u+c.t • v by abel,smul_add,smul_sub,
    smul_smul,smul_smul,smul_smul,smul_smul,B]
  calc
    _ = x+(c.w*c.h+c.l*c.b) • u := by rw [add_smul]; abel
    _ = _ := by rw [A]

theorem continuous_jump (x : E d) : Continuous (c.jump x) := by
  unfold jump middle
  fun_prop

theorem endpoint (x : E d) :
    MeasurePreserving (fun p : E d × E d => x+c.h • p.1+c.t • p.2)
      (standardPair d) (free c.r x) :=
  measurePreserving_fst.comp (c.walk_preserving x)

theorem free_step {f : E d → ℝ} (x : E d) (hf : Integrable f (free c.r x)) (m : Measurable f) :
    Integrable (fun u => ∫ y, f y ∂free c.t (x+c.h • u)) (stdGaussian (E d)) ∧
    (∫ u, (∫ y, f y ∂free c.t (x+c.h • u)) ∂stdGaussian (E d)) = ∫ y, f y ∂free c.r x := by
  have p := c.endpoint x
  have g := (p.integrable_comp hf.aestronglyMeasurable).mpr hf
  simp_rw [free_integral m c.t]
  refine ⟨g.integral_prod_left,?_⟩
  rw [← p.map_eq,integral_map p.measurable.aemeasurable m.aestronglyMeasurable]
  exact (integral_prod _ g).symm

end Split

end BabaiDiameter.LogLog.Bridge
