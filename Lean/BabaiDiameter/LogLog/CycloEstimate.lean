import BabaiDiameter.LogLog.CycloDeterminant

/-! Bound the integral Vandermonde quotient at one embedding where its norm
is at least one. This avoids computing the two internal discriminants. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Matrix Finset

variable {K : Type*} [Field K] {f : ℤ[X]} {p d : ℕ} {M : ℝ}

theorem embed_root (φ : K →+* ℂ) {x : K} (h : aeval x f = 0) : aeval (φ x) f = 0 := by
  have eq := f.map_aeval_eq_aeval_map (φ:=RingHom.id ℤ) (ψ:=φ) (by ext; simp) x
  simpa only [h,map_zero,Polynomial.map_id] using eq.symm

theorem joined_injective [NumberField K] (mon : f.Monic) (irr : Irreducible f)
    (big : 1 < M) (all : ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ M)
    (attain : ∃ z : ℂ, aeval z f = 0 ∧ ‖z‖ = M)
    (hp : p.Prime) (wide : f.natDegree ^ 2 < p-1) {α : Fin d → K}
    (inj : Function.Injective α) (root : ∀ i, aeval (α i) f = 0) :
    Function.Injective (joined α p) := by
  let φ := (IsAlgClosed.lift (R:=ℚ) (S:=K) (M:=ℂ)).toRingHom
  have disj (i j) : α i ≠ α j ^ p := by
    intro e
    have h := embed_root φ (root i)
    rw [e,map_pow] at h
    exact powers_not_roots mon irr big all attain hp (embed_root φ (root j)) h
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [joined,Fin.append_left,Fin.append_right]
  · exact fun h => congrArg _ (inj h)
  · exact fun h => False.elim (disj _ _ h)
  · exact fun h => False.elim (disj _ _ h.symm)
  · intro h
    apply congrArg
    apply inj
    apply φ.injective
    apply powers_distinct mon hp wide (embed_root φ (root _)) (embed_root φ (root _))
    rw [← map_pow,← map_pow,h]

theorem exists_large_embedding [NumberField K] {x : K} (nz : x ≠ 0) (a : IsIntegral ℤ x) :
    ∃ φ : K →+* ℂ, 1 ≤ ‖φ x‖ := by
  by_contra! tiny
  obtain ⟨m,hm,eq⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ nz a
    (fun φ => (tiny φ).le)
  let φ := (IsAlgClosed.lift (R:=ℚ) (S:=K) (M:=ℂ)).toRingHom
  have bad := pow_lt_one₀ (norm_nonneg _) (tiny φ) hm.ne'
  rw [← norm_pow,← map_pow,eq,map_one,norm_one] at bad
  exact lt_irrefl _ bad

theorem vandermonde_bound {n : ℕ} (α : Fin n → ℂ) {r : ℝ} (hr : 1 ≤ r)
    (small : ∀ i, ‖α i‖ ≤ r) :
    ‖(vandermonde α).det‖ ≤ (n:ℝ)^n * r^(n*n) := by
  have each (σ : Equiv.Perm (Fin n)) :
      ‖(((Equiv.Perm.sign σ : ℤˣ):ℤ):ℂ) * ∏ i, vandermonde α (σ i) i‖ ≤ (r^n)^n := by
    have sign : ‖(((Equiv.Perm.sign σ : ℤˣ):ℤ):ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    rw [norm_mul,sign,one_mul,norm_prod]
    have goal := prod_le_prod₀ (s:=univ) (f:=fun i : Fin n => ‖vandermonde α (σ i) i‖)
      (g:=fun _ => r^n) (fun _ _ => norm_nonneg _) (fun i _ => by
        rw [vandermonde_apply,norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) (small _) _).trans
          (pow_le_pow_right₀ hr i.isLt.le))
    simpa only [prod_const,card_univ,Fintype.card_fin] using goal
  rw [det_apply']
  refine (norm_sum_le _ _).trans ((sum_le_sum fun σ _ => each σ).trans ?_)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,← pow_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow n)
    (pow_nonneg (zero_le_one.trans hr) _)

theorem gap_input (mon : f.Monic) (irr : Irreducible f)
    (big : 1 < M) (all : ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ M)
    (attain : ∃ z : ℂ, aeval z f = 0 ∧ ‖z‖ = M)
    (hp : p.Prime) (wide : f.natDegree ^ 2 < p-1) :
    let n := f.natDegree + f.natDegree
    (p:ℝ)^f.natDegree ≤ (n:ℝ)^n * (M^p)^(n*n) := by
  obtain ⟨K,field,nf,α,inj,root⟩ := splitting_roots mon irr
  obtain ⟨t,integral,eq⟩ := determinant_multiple mon hp root
  have nz := det_vandermonde_ne_zero_iff.mpr
    (joined_injective mon irr big all attain hp wide inj root)
  have tn : t ≠ 0 := fun e => nz (by rw [eq,e,mul_zero])
  obtain ⟨φ,large⟩ := exists_large_embedding tn integral
  let v := φ ∘ joined α p
  have bound (i) : ‖v i‖ ≤ M^p := by
    cases i using Fin.addCases with
    | left i =>
      rw [show v (Fin.castAdd _ i) = φ (α i) by simp only [v,Function.comp_apply,joined,Fin.append_left]]
      exact (all _ (embed_root φ (root i))).trans (le_self_pow₀ big.le hp.ne_zero)
    | right i =>
      simp only [v,Function.comp_apply,joined,Fin.append_right,map_pow,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (all _ (embed_root φ (root i))) _
  have map : φ.mapMatrix (vandermonde (joined α p)) = vandermonde v := by
    ext i j
    simp only [v,Function.comp_apply,RingHom.mapMatrix_apply,Matrix.map_apply,
      vandermonde_apply,map_pow]
  have e := congrArg φ eq
  rw [RingHom.map_det,map,map_mul,map_pow,map_natCast] at e
  have top := vandermonde_bound v (one_le_pow₀ big.le) bound
  rw [e,norm_mul,norm_pow,Complex.norm_natCast] at top
  exact (le_mul_of_one_le_right (by positivity) large).trans top

end BabaiDiameter.LogLog.Cyclo
