import BabaiDiameter.LogLog.CycloSeparation

/-! The Vandermonde determinant on the two root sets is a multiple of p^d
in the ring of algebraic integers. Use monic column polynomials in increasing
degree, with f as a factor in each of the final d columns. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Matrix

variable {K : Type*} [Field K] {f : ℤ[X]} {p d : ℕ}

theorem expanded_multiple (hp : p.Prime) (f : ℤ[X]) :
    C (p:ℤ) ∣ expand ℤ p f - f^p := by
  let _ := Fact.mk hp
  have zero : (expand ℤ p f - f^p).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub,map_expand,Polynomial.map_pow,ZMod.expand_card,sub_self]
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have eq := congrArg (fun q : (ZMod p)[X] => q.coeff i) zero
  rwa [coeff_map,coeff_zero] at eq

theorem integral_eval {x : K} (h : IsIntegral ℤ x) (g : ℤ[X]) : IsIntegral ℤ (aeval x g) := by
  induction g using Polynomial.induction_on' with
  | add u v hu hv => rw [map_add]; exact hu.add hv
  | monomial i a =>
    rw [aeval_monomial]
    exact (isIntegral_algebraMap).mul (h.pow i)

theorem root_value_divides (hp : p.Prime) (mon : f.Monic) {x : K} (hx : aeval x f = 0) :
    ∃ t : K, IsIntegral ℤ t ∧ aeval (x^p) f = p*t := by
  obtain ⟨g,hg⟩ := expanded_multiple hp f
  refine ⟨aeval x g,integral_eval (show IsIntegral ℤ x from ⟨f,mon,hx⟩) g,?_⟩
  have e : aeval (x^p) f = aeval x (expand ℤ p f) := by
    rw [aeval_def,eval₂_eq_eval_map,aeval_def,eval₂_eq_eval_map,map_expand,expand_eval]
  have eq := congrArg (aeval x) hg
  rw [map_sub,map_pow,hx,zero_pow hp.ne_zero,sub_zero,map_mul,aeval_C,map_natCast] at eq
  exact e.trans eq

theorem det_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (w : ι → K)
    (div : ∀ i j, ∃ t : K, IsIntegral ℤ t ∧ M i j = w j * t) :
    ∃ t : K, IsIntegral ℤ t ∧ M.det = (∏ j, w j)*t := by
  choose a ha eq using div
  let A : Matrix ι ι K := Matrix.of a
  refine ⟨A.det,IsIntegral.det (M:=A) ha,?_⟩
  rw [← Matrix.det_mul_row]
  congr 1
  exact Matrix.ext (fun i j => eq i j)

def joined (α : Fin d → K) (p : ℕ) : Fin (d+d) → K := Fin.append α (fun i => (α i)^p)

def columns (f : ℤ[X]) : Fin (f.natDegree + f.natDegree) → K[X] :=
  Fin.append (fun i : Fin f.natDegree => X ^ i.val)
    (fun i : Fin f.natDegree => f.map (algebraMap ℤ K) * X ^ i.val)

theorem columns_monic (mon : f.Monic) (j : Fin (f.natDegree + f.natDegree)) :
    (columns (K:=K) f j).Monic := by
  cases j using Fin.addCases with
  | left j => rw [columns,Fin.append_left]; exact monic_X_pow _
  | right j => rw [columns,Fin.append_right]; exact (mon.map _).mul (monic_X_pow _)

theorem columns_degree (mon : f.Monic) (j : Fin (f.natDegree + f.natDegree)) :
    (columns (K:=K) f j).natDegree = j.val := by
  cases j using Fin.addCases with
  | left j => rw [columns,Fin.append_left,natDegree_X_pow,Fin.val_castAdd]
  | right j =>
    rw [columns,Fin.append_right,natDegree_mul (mon.map _).ne_zero (monic_X_pow _).ne_zero,
      mon.natDegree_map,natDegree_X_pow,Fin.val_natAdd]

theorem determinant_multiple (mon : f.Monic) (hp : p.Prime) {α : Fin f.natDegree → K}
    (root : ∀ i, aeval (α i) f = 0) :
    ∃ t : K, IsIntegral ℤ t ∧ (vandermonde (joined α p)).det = (p:K)^f.natDegree * t := by
  let w : Fin (f.natDegree + f.natDegree) → K :=
    Fin.append (fun _ : Fin f.natDegree => 1) (fun _ : Fin f.natDegree => p)
  have prod : (∏ i, w i) = (p:K)^f.natDegree := by
    rw [Fin.prod_univ_add]
    simp only [w,Fin.append_left,Fin.append_right,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,one_pow,one_mul]
  have integral (i) : IsIntegral ℤ (α i) := ⟨f,mon,root i⟩
  have joint (i) : IsIntegral ℤ (joined α p i) := by
    cases i using Fin.addCases with
    | left i => rw [joined,Fin.append_left]; exact integral i
    | right i => rw [joined,Fin.append_right]; exact (integral i).pow p
  rw [← prod,det_eval_matrixOfPolynomials_eq_det_vandermonde _ (columns f)
    (columns_degree mon) (columns_monic mon)]
  apply det_scale
  intro i j
  unfold w
  rw [Matrix.of_apply]
  cases j using Fin.addCases with
  | left j =>
    rw [columns,Fin.append_left,Fin.append_left,eval_pow,eval_X]
    exact ⟨_,(joint i).pow _,(one_mul _).symm⟩
  | right j =>
    rw [columns,Fin.append_right,Fin.append_right,eval_mul,eval_pow,eval_X,
      eval_map,← aeval_def]
    cases i using Fin.addCases with
    | left i =>
      rw [joined,Fin.append_left,root i,zero_mul]
      exact ⟨0,isIntegral_zero,(mul_zero _).symm⟩
    | right i =>
      obtain ⟨t,ht,eq⟩ := root_value_divides hp mon (root i)
      rw [joined,Fin.append_right,eq,mul_assoc]
      exact ⟨_,ht.mul (((integral i).pow p).pow _),rfl⟩

end BabaiDiameter.LogLog.Cyclo
