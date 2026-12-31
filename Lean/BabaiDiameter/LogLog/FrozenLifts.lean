import BabaiDiameter.LogLog.FrozenFreeLift

/-! Project a paired subgroup onto its first coordinate and lift its
generators, keeping the permutation coordinates on short words. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN
open scoped Classical

theorem marked_image {G F I : Type} [Group G] [Group F] {H : Subgroup G}
    (D : Finset H) (α : H →* F) (π : H → Equiv.Perm I) (P : Finset I) :
    (Subgroup.closure {x : H | x ∈ D ∧ ∀ i ∈ P, π x i = i}).map α ≤
      (Subgroup.closure (mark (alphabet D α π) P)).map (MonoidHom.fst F (Equiv.Perm I)) := by
  rw [MonoidHom.map_closure,MonoidHom.map_closure]
  apply Subgroup.closure_mono
  rintro _ ⟨x,⟨hx,fix⟩,rfl⟩
  exact ⟨pair α π x,⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,fix⟩,rfl⟩

theorem paired_lifts {G F I : Type} [Group G] [Finite G] [Group F] [Finite F] [Fintype I] [Nonempty I]
    (V : BallSystem G) (H : Subgroup G) (D : Finset H) (short : ∀ x ∈ D, x.val ∈ V.sets 2)
    (α : H →* F) (π : H → Equiv.Perm I) (Z j : ℕ) (large : 10^10 ≤ Z)
    (size : Real.log (Nat.card (F × Equiv.Perm I)) ≤ 2*(Z:ℝ)) (dim : Fintype.card I ≤ Z)
    (μ : I → ℝ) (nonneg : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (depth : (4:ℝ)^j ≤ (Z:ℝ)^10) (trivial : Subgroup.derivedSeries F (j+1) = ⊥)
    (mul : ∀ x y : H, InWindow V Z x → InWindow V Z y → InWindow V Z (x*y) →
      π (x*y) = π x * π y)
    (central : ∀ x : H, InWindow V Z x → α x = 1 → π x = 1) :
    ∃ (P : Finset I) (N : Subgroup F) (n : ℕ) (τ : FreeGroup (Fin n) →* H),
      (P.card:ℝ) ≤ 64*Real.log (Fintype.card I) ∧ IsMulCommutative N ∧ n ≤ 4*Z ∧
      (∀ u, (τ u).val ∈ V.sets (2*(Z:ℝ)^16*u.toWord.length)) ∧ (α.comp τ).range = N ∧
      (∃ (B : I → Type) (_ : ∀ i, CommGroup (B i)) (_ : ∀ i, Finite (B i))
        (b : ∀ i, FreeGroup (Fin n) →* B i), (∀ i, Function.Surjective (b i)) ∧
        (∀ i, Nat.card (B i) ≤ Fintype.card I) ∧
        (∀ i u, u.toWord.length ≤ Z^80 → (b i u = 1 ↔ π (τ u) i = i)) ∧
        ∀ i, ∑ k ∈ Finset.univ.filter
          (fun k => ¬Function.Surjective (fun u : FreeGroup (Fin n) => (b i u,b k u))),
          μ k ≤ 1/32) ∧
      (Subgroup.closure {x : H | x ∈ D ∧ ∀ i ∈ P, π x i = i}).map α ≤
        Subgroup.normalizer (N : Set F) ∧
      Layers.term ((Subgroup.closure {x : H | x ∈ D ∧ ∀ i ∈ P, π x i = i}).map α) j ≤ N := by
  have a : Compatible V Z α π := ⟨mul,central⟩
  obtain ⟨P,M,n,y,points,ab,count,cost,onto,⟨B,cg,f,b,ontoB,card,fix,mass⟩,norm,term⟩ :=
    paired_quotients (alphabet D α π) Z j large size dim μ nonneg total depth trivial
      (a.kernel large short)
  have room : 2*(Z:ℝ)^16 ≤ (Z:ℝ)^390 := by
    apply le_trans _ (scale_bounds large).2.1
    linarith only [show 0 ≤ (Z:ℝ)^16 by positivity]
  choose x small lift using fun i =>
    a.ball_lift large short (t:=(Z:ℝ)^16) (by positivity) room (cost i)
  let q := MonoidHom.fst F (Equiv.Perm I)
  have inc := marked_image D α π P
  refine ⟨P,M.map q,n,FreeGroup.lift x,points,?_,count,lift_length (by positivity) small,
    lift_range lift onto,⟨B,cg,f,b,ontoB,card,?_,mass⟩,inc.trans norm,(Layers.mono inc j).trans term⟩
  · apply Subgroup.commutator_self_eq_bot_iff.mp
    rw [← Subgroup.map_commutator,Subgroup.commutator_self_eq_bot_iff.mpr ab,Subgroup.map_bot]
  · intro i u len
    have eq : π (FreeGroup.lift x u) = (FreeGroup.lift y u).val.2 :=
      congrArg Prod.snd (a.lift_value large small lift u len)
    rw [eq]
    exact fix i u

end BabaiDiameter.LogLog.Frozen
