import BabaiDiameter.ClassSize.Extend

/-! Simultaneous independence of a list and its two images. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Module Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype K]
    [FiniteDimensional K V] (A B : V →ₗ[K] V)

theorem build (m : ℕ) (large : ∀ p, p ≠ 0 →
    3*m+4 ≤ finrank K (LinearMap.range (combination A B p))) :
    ∃ u : Fin m → V,
      finrank K (triple A B (span K (Set.range u))) = 3*m := by
  induction m with
  | zero =>
    let u := fun _ : Fin 0 => (0:V)
    refine ⟨u,?_⟩
    have e : Set.range u = ∅ := by ext x; simp
    rw [e,Submodule.span_empty]
    rw [triple,Submodule.map_bot,Submodule.map_bot,bot_sup_eq,bot_sup_eq]
    simp
  | succ m ih =>
    obtain ⟨u,hu⟩ := ih (fun p hp => le_trans (by omega) (large p hp))
    obtain ⟨v,hv⟩ := avoid (triple A B (span K (Set.range u))) (combination A B)
      (by
        intro p hp
        rw [hu]
        exact le_trans (by omega) (large p hp))
    refine ⟨Fin.cons v u,?_⟩
    rw [Fin.range_cons,span_insert,sup_comm,expand,increase A B _ v hv,hu,Nat.mul_succ]

end BabaiDiameter.ClassSize
