import BabaiDiameter.LogLog.CycloMaximum

/-! Uniform exponents for the integral polynomial. At order `a` the exponent
`n*h/a` dominates all admissible block sizes. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo.Joint
open Polynomial

variable {D n h c k : ℕ} {P : ℤ[X]}

structure Selection (D n h c : ℕ) (P : ℤ[X]) : Prop where
  hc : 1 ≤ c
  cle : c ≤ D^(30*h)
  deg : P.natDegree ≤ 10*D^6
  peak : ∀ z : ℂ, orderOf z = n →
    (X-C z)^h ∣ P.map (algebraMap ℤ ℂ) - C (c:ℂ) * (X-C z)^(h-1)
  outside : ∀ (z : ℂ) (k : ℕ), 1 ≤ orderOf z → orderOf z ≤ 2*D^2 → orderOf z ≠ n →
    orderOf z * k ≤ n*h → (X-C z)^k ∣ P.map (algebraMap ℤ ℂ)

theorem select_polynomial (d2 : 2 ≤ D) (hn : 1 ≤ n) (le : n ≤ 2*D^2) (hh : 1 ≤ h)
    (hd : h ≤ D) : ∃ c P, Selection D n h c P := by
  let k (a : ℕ) := n*h / a
  obtain ⟨c,P,hc,cle,deg,dvd,peak⟩ :=
    integral_projection d2 hn le hh hd k (fun a _ => Nat.mul_div_le _ _)
  refine ⟨c,P,hc,cle,deg,fun z e => peak z (IsPrimitiveRoot.iff_orderOf.mpr e),?_⟩
  intro z r lo hi ne cost
  let s := (Finset.Icc 1 (2*D^2)).erase n
  have mem : orderOf z ∈ s := Finset.mem_erase.mpr ⟨ne,Finset.mem_Icc.mpr ⟨lo,hi⟩⟩
  have dv : cyclotomic (orderOf z) ℤ ^ k (orderOf z) ∣ P :=
    (Finset.dvd_prod_of_mem (fun a => cyclotomic a ℤ ^ k a) mem).trans
      ((dvd_mul_left _ _).trans dvd)
  have lifted := Polynomial.map_dvd (algebraMap ℤ ℂ) dv
  rw [Polynomial.map_pow,map_cyclotomic] at lifted
  have root : X-C z ∣ cyclotomic (orderOf z) ℂ :=
    dvd_iff_isRoot.mpr ((IsPrimitiveRoot.orderOf z).isRoot_cyclotomic lo)
  have lim : r ≤ k (orderOf z) := (Nat.le_div_iff_mul_le lo).mpr (by rwa [mul_comm])
  exact (pow_dvd_pow_of_dvd root r).trans ((pow_dvd_pow _ lim).trans lifted)

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A : Module.End ℂ E} {z : ℂ} {x : E}

theorem power_zero (T : Module.End ℂ E) (nil : (T^k) x = 0) (le : k ≤ h) :
    (T^h) x = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm,pow_add,mul_apply_eq_comp,nil,map_zero]

theorem Selection.kill (sel : Selection D n h c P) (lo : 1 ≤ orderOf z)
    (hi : orderOf z ≤ 2*D^2) (ne : orderOf z ≠ n) (cost : orderOf z*k ≤ n*h)
    (nil : ((A - z • 1)^k) x = 0) : (aeval A P) x = 0 := by
  obtain ⟨q,dvd⟩ := sel.outside z k lo hi ne cost
  rw [← aeval_map_algebraMap ℂ,dvd,mul_comm,map_mul,mul_apply_eq_comp,map_pow,map_sub,
    aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,nil,map_zero]

theorem Selection.retain (sel : Selection D n h c P) (ord : orderOf z = n)
    (nil : ((A - z • 1)^h) x = 0) :
    (aeval A P) x = (c:ℂ) • (((A - z • 1)^(h-1)) x) := by
  rw [← aeval_map_algebraMap ℂ]
  exact peak_value nil (sel.peak z ord)

end BabaiDiameter.LogLog.Cyclo.Joint
