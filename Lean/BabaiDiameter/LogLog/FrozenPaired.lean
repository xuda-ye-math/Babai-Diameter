import BabaiDiameter.LogLog.FrozenNormalizer
import BabaiDiameter.LogLog.FrozenDerived

/-! Short paired generators with a common normalizer and a derived-series bound. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN
open scoped Classical

theorem paired_generators {F I : Type} [Group F] [Finite F] [Fintype I] [Nonempty I]
    (S : Finset (F × Equiv.Perm I)) (Z j : ℕ) (large : 10^10 ≤ Z)
    (size : Real.log (Nat.card (F × Equiv.Perm I)) ≤ 2*(Z:ℝ)) (dim : Fintype.card I ≤ Z)
    (μ : I → ℝ) (nonneg : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (depth : (4:ℝ)^j ≤ (Z:ℝ)^10) (trivial : Subgroup.derivedSeries F (j+1) = ⊥)
    (kernel : ∀ x ∈ ball S (4*(Z:ℝ)^16),
      (MonoidHom.fst F (Equiv.Perm I)) x = 1 → (MonoidHom.snd F (Equiv.Perm I)) x = 1) :
    ∃ (P : Finset I) (N : Subgroup (F × Equiv.Perm I)) (n : ℕ) (y : Fin n → N),
      (P.card:ℝ) ≤ 64*Real.log (Fintype.card I) ∧ IsMulCommutative N ∧ n ≤ 4*Z ∧
      (∀ a, (y a).val ∈ ball S ((Z:ℝ)^16)) ∧
      Subgroup.closure (Set.range y) = ⊤ ∧
      (∀ i, ∑ k ∈ Finset.univ.filter (Bad (MonoidHom.snd F (Equiv.Perm I)) N i), μ k ≤ 1/32) ∧
      (Subgroup.closure (mark S P)).map (MonoidHom.fst F (Equiv.Perm I)) ≤
        Subgroup.normalizer ((N.map (MonoidHom.fst F (Equiv.Perm I))) : Set F) ∧
      Layers.term ((Subgroup.closure (mark S P)).map (MonoidHom.fst F (Equiv.Perm I))) j ≤
        N.map (MonoidHom.fst F (Equiv.Perm I)) := by
  let p := MonoidHom.snd F (Equiv.Perm I)
  obtain ⟨P,r,points,lo,hi,same,mass⟩ := choose_points Z large size dim p μ nonneg total
    (paired S j) (fun sub le => paired_mono sub le)
    (fun _ _ _ hx => paired_fix hx) (paired_abelian trivial kernel)
  have le : r ≤ Z^16 := by omega
  obtain ⟨n,y,count,short,gen⟩ := paired_sparse (S:=S) (j:=j) (P:=P) size le
  exact ⟨P,paired S j P r,n,y,points,paired_abelian trivial kernel P r le,count,short,gen,mass,
    paired_map_normalizer same,paired_term large size depth lo⟩

end BabaiDiameter.LogLog.Frozen
