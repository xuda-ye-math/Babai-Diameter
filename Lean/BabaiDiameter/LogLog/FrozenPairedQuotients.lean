import BabaiDiameter.LogLog.FrozenPaired

/-! Point-stabilizer quotients of the paired group give the actions and
mass bounds used by the free-group argument. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN
open scoped Classical

theorem paired_quotients {F I : Type} [Group F] [Finite F] [Fintype I] [Nonempty I]
    (S : Finset (F × Equiv.Perm I)) (Z j : ℕ) (large : 10^10 ≤ Z)
    (size : Real.log (Nat.card (F × Equiv.Perm I)) ≤ 2*(Z:ℝ)) (dim : Fintype.card I ≤ Z)
    (μ : I → ℝ) (nonneg : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (depth : (4:ℝ)^j ≤ (Z:ℝ)^10) (trivial : Subgroup.derivedSeries F (j+1) = ⊥)
    (kernel : ∀ x ∈ ball S (4*(Z:ℝ)^16),
      (MonoidHom.fst F (Equiv.Perm I)) x = 1 → (MonoidHom.snd F (Equiv.Perm I)) x = 1) :
    ∃ (P : Finset I) (N : Subgroup (F × Equiv.Perm I)) (n : ℕ) (y : Fin n → N),
      (P.card:ℝ) ≤ 64*Real.log (Fintype.card I) ∧ IsMulCommutative N ∧ n ≤ 4*Z ∧
      (∀ a, (y a).val ∈ ball S ((Z:ℝ)^16)) ∧
      let β := FreeGroup.lift y
      Function.Surjective β ∧
      (∃ (B : I → Type) (_ : ∀ i, CommGroup (B i)) (_ : ∀ i, Finite (B i))
        (b : ∀ i, FreeGroup (Fin n) →* B i), (∀ i, Function.Surjective (b i)) ∧
        (∀ i, Nat.card (B i) ≤ Fintype.card I) ∧
        (∀ i u, b i u = 1 ↔ (β u).val.2 i = i) ∧
        ∀ i, ∑ k ∈ Finset.univ.filter
          (fun k => ¬Function.Surjective (fun u : FreeGroup (Fin n) => (b i u,b k u))),
          μ k ≤ 1/32) ∧
      (Subgroup.closure (mark S P)).map (MonoidHom.fst F (Equiv.Perm I)) ≤
        Subgroup.normalizer ((N.map (MonoidHom.fst F (Equiv.Perm I))) : Set F) ∧
      Layers.term ((Subgroup.closure (mark S P)).map (MonoidHom.fst F (Equiv.Perm I))) j ≤
        N.map (MonoidHom.fst F (Equiv.Perm I)) := by
  obtain ⟨P,N,n,y,points,ab,count,short,gen,mass,norm,term⟩ :=
    paired_generators S Z j large size dim μ nonneg total depth trivial kernel
  have onto : Function.Surjective (FreeGroup.lift y) :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr gen
  let p := MonoidHom.snd F (Equiv.Perm I)
  obtain ⟨B,cg,f,b,ontoB,card,fix,eq⟩ := quotient_actions p ab (FreeGroup.lift y) onto
  refine ⟨P,N,n,y,points,ab,count,short,onto,⟨B,cg,f,b,ontoB,card,fix,?_⟩,norm,term⟩
  intro i
  have e : Finset.univ.filter (Bad p N i) = Finset.univ.filter
      (fun k => ¬Function.Surjective (fun u : FreeGroup (Fin n) => (b i u,b k u))) := by
    ext k
    simp only [Finset.mem_filter,eq]
  rw [← e]
  exact mass i

end BabaiDiameter.LogLog.Frozen
