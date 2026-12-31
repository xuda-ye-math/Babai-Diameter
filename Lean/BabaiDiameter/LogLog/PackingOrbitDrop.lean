import BabaiDiameter.LogLog.PackingOrbitKernel

/-! A high logarithmic order per point persists on a smaller action
when we restrict to invariant subsets or pass to components. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing.Orbit
open Subgroup Equiv Real Depth.Normalizer
variable {I : Type} [Finite I] {K : Subgroup (Perm I)}

def Large {I : Type} (K : Subgroup (Perm I)) :=
  10^7*(Nat.card I:ℝ) < log (Nat.card K)

def Drop {I : Type} (K : Subgroup (Perm I)) :=
  ∃ J : Type, Finite J ∧ Nat.card J < Nat.card I ∧ ∃ p : K →* Perm J, Large p.range

omit [Finite I] in
theorem large_degree (big : Large K) : Nontrivial I := by
  by_contra! small
  have one : Nat.card K = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  unfold Large at big
  rw [one,Nat.cast_one,log_one] at big
  exact big.not_ge (by positivity)

private theorem log_pair {A B C : Type} [Group A] [Finite A] [Group B] [Finite B]
    [Group C] [Finite C] (p : A →* B) (q : A →* C)
    (inj : ∀ u v : A, p u = p v → q u = q v → u = v) :
    log (Nat.card A) ≤ log (Nat.card p.range) + log (Nat.card q.range) := by
  let f (u : A) := (p.rangeRestrict u,q.rangeRestrict u)
  have h : Function.Injective f := by
    intro u v eq
    exact inj u v (congrArg (fun z => z.1.val) eq) (congrArg (fun z => z.2.val) eq)
  have le := Nat.card_le_card_of_injective _ h
  rw [Nat.card_prod] at le
  have x := log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr le)
  rwa [Nat.cast_mul,log_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
    (Nat.cast_pos.mpr Nat.card_pos).ne'] at x

theorem split_action (big : Large K) (h : ¬Transitive K) : Drop K := by
  unfold Transitive at h
  push Not at h
  obtain ⟨x,y,out⟩ := h
  let A := block K x
  let B : Set I := Aᶜ
  have ha : K ≤ keep A := fun ⦃g⦄ hg => preserve_block (le_normalizer hg)
    (show g x ∈ block K x from ⟨g,hg,rfl⟩)
  have hb : K ≤ keep B := fun ⦃g⦄ hg z => not_congr (ha hg z)
  let p := (restrict A).comp (inclusion ha)
  let q := (restrict B).comp (inclusion hb)
  have inj (u v : K) (e : p u = p v) (f : q u = q v) : u = v := by
    apply Subtype.ext
    apply Perm.ext
    intro z
    by_cases hz : z ∈ A
    · exact congrArg Subtype.val (DFunLike.congr_fun e (⟨z,hz⟩ : A))
    · exact congrArg Subtype.val (DFunLike.congr_fun f (⟨z,hz⟩ : B))
  have size : Nat.card A + Nat.card B = Nat.card I := by
    unfold B
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_add_ncard_compl]
  have a : 0 < Nat.card A := by
    rw [Nat.card_coe_set_eq]
    exact block_pos _ _
  have b : 0 < Nat.card B := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_pos (Set.toFinite B)).mpr ⟨y,fun ⟨g,hg,e⟩ => out _ hg e⟩
  by_cases left : Large p.range
  · exact ⟨A,inferInstance,by omega,p,left⟩
  refine ⟨B,inferInstance,by omega,q,?_⟩
  unfold Large at big left ⊢
  rw [← size,Nat.cast_add] at big
  linarith only [big,log_pair p q inj,not_lt.mp left]

private theorem log_kernel {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
    (p : A →* B) : log (Nat.card A) = log (Nat.card p.range) + log (Nat.card p.ker) := by
  rw [p.ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange p).toEquiv,Nat.cast_mul,
    log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne']

theorem components (big : Large K) (trans : Transitive K) (bad : ¬Rich K) : Drop K := by
  classical
  let _ := Fintype.ofFinite I
  have nt := large_degree big
  obtain ⟨r,least⟩ := least trans
  have depth := fewer least
  have bound := kernel_bound trans least bad
  rw [← Nat.card_eq_fintype_card] at bound
  have pos : 0 < Nat.card I := Nat.card_pos
  refine ⟨parts (network K r),inferInstance,by omega,componentAction K r,?_⟩
  have card : (Nat.card (parts (network K r)):ℝ) * 2 ≤ Nat.card I := by exact_mod_cast depth
  unfold Large at big ⊢
  linarith only [big,bound,log_kernel (componentAction K r),card,Nat.cast_nonneg (α := ℝ) (Nat.card I)]

end BabaiDiameter.LogLog.Packing.Orbit
