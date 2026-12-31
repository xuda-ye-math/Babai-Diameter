import BabaiDiameter.LogLog.CycloFinite

/-! Two disjoint ordered sets of roots for the Vandermonde estimate. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial IntermediateField Module

variable {f : ℤ[X]} {D p : ℕ}

theorem splitting_roots (mon : f.Monic) (irr : Irreducible f) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : Fin f.natDegree → K),
      Function.Injective α ∧ ∀ i, aeval (α i) f = 0 := by
  let g := f.map (algebraMap ℤ ℚ)
  have ir : Irreducible g := mon.isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp irr
  let K := g.SplittingField
  let _ : NumberField K := NumberField.mk
  have card : Fintype.card (g.rootSet K) = f.natDegree :=
    (card_rootSet_eq_natDegree ir.separable (SplittingField.splits g)).trans (mon.natDegree_map _)
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨K,inferInstance,inferInstance,fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  intro i
  rw [← aeval_map_algebraMap ℚ]
  exact (mem_rootSet.mp (e i).property).2

theorem simple_degree {K L : Type*} [Field K] [Field L] [Algebra K L]
    (mon : f.Monic) {x : L} (hx : aeval x f = 0) :
    finrank K K⟮x⟯ ≤ f.natDegree := by
  have h : IsIntegral ℤ x := ⟨f,mon,hx⟩
  rw [adjoin.finrank (h.tower_top (A:=K))]
  have eq : aeval x (f.map (algebraMap ℤ K)) = 0 := (aeval_map_algebraMap K x f).trans hx
  exact (natDegree_le_of_dvd (minpoly.dvd K x eq) (mon.map _).ne_zero).trans (mon.natDegree_map _).le

theorem ratio_degree (mon : f.Monic) {x y : ℂ} (hx : aeval x f = 0) (hy : aeval y f = 0)
    (hp : p.Prime) (prim : IsPrimitiveRoot (x/y) p) : p-1 ≤ f.natDegree^2 := by
  let K := ℚ⟮x⟯
  let L := (↥K)⟮y⟯
  let _ : FiniteDimensional ℚ K :=
    adjoin.finiteDimensional (show IsIntegral ℤ x from ⟨f,mon,hx⟩).tower_top
  let _ : FiniteDimensional K L :=
    adjoin.finiteDimensional (show IsIntegral ℤ y from ⟨f,mon,hy⟩).tower_top
  let _ := FiniteDimensional.trans ℚ K L
  let xs : K := ⟨x,mem_adjoin_simple_self _ _⟩
  let z : L := algebraMap K L xs / ⟨y,mem_adjoin_simple_self _ _⟩
  have zeq : algebraMap L ℂ z = x/y := by
    unfold z
    rw [map_div₀,← IsScalarTower.algebraMap_apply K L ℂ]
    rfl
  have pr : IsPrimitiveRoot z p := by
    rw [← zeq] at prim
    exact prim.of_map_of_injective (algebraMap L ℂ).injective
  have lo := minpoly.natDegree_le (A:=ℚ) z
  rw [← cyclotomic_eq_minpoly_rat pr hp.pos,natDegree_cyclotomic,Nat.totient_prime hp,
    ← finrank_mul_finrank ℚ K L] at lo
  rw [sq]
  exact lo.trans (Nat.mul_le_mul (simple_degree (K:=ℚ) mon hx) (simple_degree (K:=K) mon hy))

theorem powers_distinct (mon : f.Monic) (hp : p.Prime) (big : f.natDegree ^ 2 < p-1)
    {x y : ℂ} (hx : aeval x f = 0) (hy : aeval y f = 0) (eq : x^p = y^p) : x = y := by
  by_cases yz : y = 0
  · subst y
    rw [zero_pow hp.ne_zero] at eq
    exact eq_zero_of_pow_eq_zero eq
  have one : (x/y)^p = 1 := by rw [div_pow,eq,div_self (pow_ne_zero _ yz)]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one one) with e | e
  · exact (div_eq_one_iff_eq yz).mp (orderOf_eq_one_iff.mp e)
  · exact False.elim (big.not_ge (ratio_degree mon hx hy hp (IsPrimitiveRoot.iff_orderOf.mpr e)))

theorem powers_not_roots (mon : f.Monic) (irr : Irreducible f)
    {M : ℝ} (big : 1 < M) (all : ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ M)
    (attain : ∃ z : ℂ, aeval z f = 0 ∧ ‖z‖ = M)
    (hp : p.Prime) {x : ℂ} (hx : aeval x f = 0) : aeval (x^p) f ≠ 0 := by
  intro root
  let g := expand ℤ p f
  have eval (z : ℂ) : aeval z g = aeval (z^p) f := by
    rw [aeval_def,eval₂_eq_eval_map,map_expand,expand_eval,aeval_def,eval₂_eq_eval_map]
  have dvd := minpoly.dvd ℚ x
    (show aeval x (g.map (algebraMap ℤ ℚ)) = 0 by rw [aeval_map_algebraMap,eval,root])
  rw [← rat_minpoly mon irr hx] at dvd
  obtain ⟨z,hz,top⟩ := attain
  have z0 : aeval (z^p) f = 0 := by
    rw [← eval,← aeval_map_algebraMap ℚ]
    apply eq_zero_of_zero_dvd
    rw [← hz,← aeval_map_algebraMap ℚ z f]
    exact map_dvd (aeval z) dvd
  have lo := all _ z0
  rw [norm_pow,top] at lo
  exact (pow_lt_pow_right₀ big hp.one_lt).not_ge (by rwa [pow_one])

end BabaiDiameter.LogLog.Cyclo
