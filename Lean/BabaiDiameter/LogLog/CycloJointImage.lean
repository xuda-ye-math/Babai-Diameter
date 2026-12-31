import BabaiDiameter.LogLog.CycloSelect

/-! Only joint spaces of full order and full depth can contribute.
Their images are simultaneous eigenspaces for the entire family. -/
set_option autoImplicit false

open Polynomial

namespace BabaiDiameter.LogLog.Cyclo.Joint
open Module.End

variable {E G : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  {U : G →* Module.End ℂ E} {μ : G → ℂ} {h : ℕ}
  {D Z n : ℕ} {S : Set G}
  {ν : G → ℂ} {m k : ℕ}
  {b : G} {x : E} {P : ℤ[X]} {c : ℕ}

theorem Data.killed (d : Data U S D ν m k) (sel : Selection D n h c P)
    (cost : m*k ≤ n*h) (ne : orderOf (ν b) ≠ n) (hx : x ∈ space U ν) :
    (aeval (U b) P) x = 0 := by
  obtain ⟨lo,le⟩ := d.order b
  exact sel.kill lo (le.trans d.top) ne ((Nat.mul_le_mul_right k le).trans cost)
    (d.dep.pow_zero b x hx)

theorem Data.ordinary (d : Data U S D μ n h) (sel : Selection D n h c P)
    (ord : orderOf (μ b) = n) (hx : x ∈ space U μ) (g : G) :
    U g ((aeval (U b) P) x) = μ g • ((aeval (U b) P) x) := by
  have e := shift_vector (d.dep.pow_last b g x hx)
  rw [sel.retain ord (d.dep.pow_zero b x hx),map_smul]
  change (c:ℂ) • U g ((shift U μ b^(h-1)) x) = μ g • (c:ℂ) • ((shift U μ b^(h-1)) x)
  rw [e,smul_comm]

theorem Data.period (d : Data U S D ν m k) (sel : Selection D n h c P)
    (cost : m*k ≤ n*h) (hx : x ∈ space U ν) (b g : G) :
    (U g ^ n) ((aeval (U b) P) x) = (aeval (U b) P) x := by
  by_cases e : orderOf (ν b) = n
  · obtain ⟨le,eq⟩ := d.depth_bound cost e
    rcases le.eq_or_lt with rfl | lt
    · obtain rfl := eq rfl
      have step := d.ordinary sel e hx g
      have v := aeval_apply_of_mem_apply_eq_smul (p:=X^m) step
      rwa [map_pow,aeval_X,eval_pow,eval_X,d.power,one_smul] at v
    · have zero := d.dep.pow_zero b x hx
      unfold shift at zero
      rw [sel.retain e (power_zero _ zero le),
        power_zero _ zero (show k ≤ h-1 by omega),smul_zero,map_zero]
  · rw [d.killed sel cost e hx,map_zero]

theorem Data.nonzero (d : Data U S D μ n h) (sel : Selection D n h c P)
    (ord : orderOf (μ b) = n) (hx : x ∈ space U μ) (nz : (shift U μ b ^ (h-1)) x ≠ 0) :
    (aeval (U b) P) x ≠ 0 := by
  rw [sel.retain ord (d.dep.pow_zero b x hx)]
  exact smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt sel.hc)) nz

theorem Covers.period [FiniteDimensional ℂ E] (covers : Covers U S D n h)
    (comm : ∀ g k, Commute (U g) (U k)) (sel : Selection D n h c P) (b g : G) :
    (U g)^n * (aeval (U b) P) = aeval (U b) P := by
  let T := (U g)^n * (aeval (U b) P) - aeval (U b) P
  have ker : ⊤ ≤ LinearMap.ker T := by
    rw [← span_spaces comm]
    apply iSup_le
    intro ν
    by_cases empty : space U ν = ⊥
    · rw [empty]; exact bot_le
    obtain ⟨m,k,d,cost⟩ := covers ν empty
    intro x hx
    rw [LinearMap.mem_ker]
    unfold T
    rw [LinearMap.sub_apply,mul_apply_eq_comp,d.period sel cost hx,sub_self]
  apply LinearMap.ext
  intro v
  exact sub_eq_zero.mp (show T v = 0 from ker Submodule.mem_top)

end BabaiDiameter.LogLog.Cyclo.Joint
