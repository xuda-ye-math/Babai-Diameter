import BabaiDiameter.LogLog.PackingSpreadProjection

/-! The expected squared discrepancy is exactly the one-step decrease in prediction power. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

namespace Spread
variable {G I : Type} [Group G] (p : G →* Equiv.Perm I) (μ ν : Law G)

def extend (μ ν : Law G) := ν.bind fun y => μ.map fun x => x*y

theorem ex_extend (f : G → ℝ) :
    (extend μ ν).ex f = ν.ex fun y => μ.ex fun x => f (x*y) := by
  simp only [extend,Law.ex_bind,Law.ex_map]

variable [DecidableEq I] (S : Finset I)

private theorem cross (i j : I) :
    ν.ex (fun y => μ.ex fun x => prediction p μ (S.image (p y)) x (p y i) j *
      prediction p (extend μ ν) S (x*y) i j) =
    (extend μ ν).ex (fun z => prediction p (extend μ ν) S z i j ^ 2) := by
  let h := fun z => prediction p (extend μ ν) S z i j
  have cond (x z : G) (e : record p S x = record p S z) : h x = h z := by
    unfold h
    rw [prediction_eq p _ S e]
  have total : (extend μ ν).ex (fun z => h z ^ 2) =
      (extend μ ν).ex (fun z => if p z i = j then h z else 0) := by
    simpa only [h,sq] using average p (extend μ ν) S i j h cond
  rw [total,ex_extend]
  apply Law.ex_congr
  intro y
  have step (x z : G) (e : record p (S.image (p y)) x = record p (S.image (p y)) z) :
      h (x*y) = h (z*y) := by
    apply cond
    apply (record_eq p S).mpr
    intro a ha
    rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    exact (record_eq p _).mp e _ (mem_image_of_mem _ ha)
  simpa only [map_mul,Equiv.Perm.mul_apply,h] using
    average p μ (S.image (p y)) (p y i) j (fun x => h (x*y)) step

private theorem entry_variance (i j : I) :
    ν.ex (fun y => μ.ex fun x => (prediction p μ (S.image (p y)) x (p y i) j -
      prediction p (extend μ ν) S (x*y) i j)^2) =
      ν.ex (fun y => μ.ex fun x => prediction p μ (S.image (p y)) x (p y i) j ^ 2) -
        (extend μ ν).ex (fun z => prediction p (extend μ ν) S z i j ^ 2) := by
  have a (r t : ℝ) : (r-t)^2 = r^2-2*(r*t)+t^2 := by ring
  simp only [a,Law.ex_add,Law.ex_sub,Law.ex_const_mul,cross]
  rw [ex_extend]
  ring

variable [Fintype I]

def discrepancy (y x : G) :=
  ∑ i, ∑ j, (prediction p μ (S.image (p y)) x (p y i) j -
    prediction p (extend μ ν) S (x*y) i j)^2

private theorem fixed_sample :
    ν.ex (fun y => μ.ex (fun x => discrepancy p μ ν S y x)) =
      ν.ex (fun y => μ.ex (fun x => square (prediction p μ (S.image (p y)) x))) -
      (extend μ ν).ex (fun z => square (prediction p (extend μ ν) S z)) := by
  have perm (y x : G) : square (prediction p μ (S.image (p y)) x) =
      ∑ i, ∑ j, prediction p μ (S.image (p y)) x (p y i) j ^ 2 :=
    (Equiv.sum_comp (p y) (fun i => ∑ j, prediction p μ (S.image (p y)) x i j ^ 2)).symm
  simp only [perm,discrepancy]
  simp only [square,Law.ex_sum,entry_variance,sum_sub_distrib]

variable (σ : Law (Finset I)) (symm : ∀ e : Equiv.Perm I, σ.map (fun S => S.image e) = σ)
include symm

omit [Fintype I] in
theorem invariant (f : Finset I → ℝ) :
    σ.ex (fun T => ν.ex fun y => f (T.image (p y))) = σ.ex f := by
  rw [Law.ex_comm]
  have eq (y : G) : σ.ex (fun T => f (T.image (p y))) = σ.ex f := by
    rw [← Law.ex_map σ (fun T => T.image (p y)) f,symm]
  simp only [eq,Law.ex_const]

theorem variance :
    σ.ex (fun T => ν.ex fun y => μ.ex fun x => discrepancy p μ ν T y x) =
      power p μ σ - power p (extend μ ν) σ := by
  simp only [fixed_sample,Law.ex_sub]
  rw [invariant p ν σ symm (fun T => μ.ex (fun x => square (prediction p μ T x)))]
  rfl

end Spread

end BabaiDiameter.LogLog.Packing
