import BabaiDiameter.LogLog.CycloValue

/-! Work first in the integral quotient. Mapping it to the complex numbers at
any primitive root gives the same leading coefficient. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial

variable {n h : ℕ}

theorem quotient_value (hn : 0 < n) {s : Finset ℕ}
    (idx : ∀ a ∈ s, 0 < a ∧ a ≠ n) {k : ℕ → ℕ} (bounds : ∀ a ∈ s, a*k a ≤ n*h) :
    AdjoinRoot.mk (cyclotomic n ℤ)
      (derivative (cyclotomic n ℤ) ^ (h-1) * ∏ a ∈ s, cyclotomic a ℤ ^ k a) ∣
      (cost n h : AdjoinRoot (cyclotomic n ℤ)) := by
  let _ := AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hn).prime
  have inj := AdjoinRoot.of.injective_of_monic_of_degree_pos (cyclotomic.monic n ℤ)
    (degree_cyclotomic_pos n ℤ hn)
  have nz := inj.ne (Nat.cast_ne_zero.mpr hn.ne')
  rw [map_natCast,map_zero] at nz
  let _ := NeZero.mk nz
  have z := AdjoinRoot.isRoot_root (cyclotomic n ℤ)
  rw [map_cyclotomic,isRoot_cyclotomic_iff] at z
  rw [← AdjoinRoot.aeval_eq,aeval_def,eval₂_eq_eval_map]
  simp only [Polynomial.map_mul,Polynomial.map_prod,Polynomial.map_pow,← derivative_map,map_cyclotomic]
  exact value_divides hn z idx bounds

theorem short_quotient {F : ℤ[X]} {c : ℕ} (d : AdjoinRoot.mk (cyclotomic n ℤ) F ∣
    (c : AdjoinRoot (cyclotomic n ℤ))) :
    ∃ Q : ℤ[X], Q.natDegree ≤ n ∧ AdjoinRoot.mk (cyclotomic n ℤ) (F * Q) = c := by
  obtain ⟨x,hx⟩ := d
  let m := cyclotomic.monic n ℤ
  refine ⟨AdjoinRoot.modByMonicHom m x,?_,?_⟩
  · obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.modByMonicHom_mk]
    exact (natDegree_modByMonic_le _ m).trans (natDegree_cyclotomic_le.trans (Nat.totient_le _))
  · rw [map_mul,AdjoinRoot.mk_leftInverse m x,hx]

theorem factor_at_root {R : Type*} [CommRing R] {F K : R[X]} {z c : R}
    (hz : F.IsRoot z) (eq : eval z (derivative F ^ h * K) = c) :
    (X-C z)^(h+1) ∣ F^h * K - C c * (X-C z)^h := by
  obtain ⟨G,rfl⟩ := dvd_iff_isRoot.mpr hz
  rw [eval_mul,eval_pow,derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,eval_X,
    eval_C,sub_self,zero_mul,add_zero] at eq
  have d : X-C z ∣ G^h * K - C c := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_mul,eval_pow,eval_C,eq,sub_self]
  rw [pow_succ,mul_pow,mul_assoc,mul_comm (C c),← mul_sub]
  exact mul_dvd_mul dvd_rfl d

theorem leading_term {K : ℤ[X]} {c : ℕ} (hn : 0 < n) (hh : 1 ≤ h)
    (eq : AdjoinRoot.mk (cyclotomic n ℤ) (derivative (cyclotomic n ℤ)^(h-1) * K) = c)
    {z : ℂ} (hz : IsPrimitiveRoot z n) :
    (X-C z)^h ∣ (cyclotomic n ℤ ^ (h-1) * K).map (Int.castRingHom ℂ)
      - C (c:ℂ) * (X-C z)^(h-1) := by
  let f := Int.castRingHom ℂ
  have root : eval₂ f z (cyclotomic n ℤ) = 0 := by
    rw [eval₂_eq_eval_map,map_cyclotomic]
    exact hz.isRoot_cyclotomic hn
  have coeff := congrArg (AdjoinRoot.lift f z root) eq
  rw [AdjoinRoot.lift_mk,map_natCast,eval₂_eq_eval_map,Polynomial.map_mul,Polynomial.map_pow,
    ← derivative_map,map_cyclotomic] at coeff
  have d := factor_at_root (hz.isRoot_cyclotomic hn) coeff
  rw [Nat.sub_add_cancel hh] at d
  rw [Polynomial.map_mul,Polynomial.map_pow,map_cyclotomic]
  exact d

end BabaiDiameter.LogLog.Cyclo
