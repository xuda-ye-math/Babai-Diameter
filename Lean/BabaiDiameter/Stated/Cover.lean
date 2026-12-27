import BabaiDiameter.Stated.Matrices
import BabaiDiameter.Constituent.Cover

/-! Two numerical tests on a stated projective model imply the covering condition. -/
set_option autoImplicit false
namespace BabaiDiameter.Stated
open CFSG.Open Matrix Module Carriers
open Real (log log_le_log log_nonneg log_pow)
variable {G K I : Type} [Group G] [Field K] [Fintype I] [DecidableEq I]
  {H : Subgroup (GL I K)}

open Assembly

def Dense (G : Type) (d q : ℕ) : Prop :=
  2*(d:ℝ)^2*log q ≤ 5*log (Nat.card G)

theorem of_model [Fintype G] [IsSimpleGroup G] [Finite K] (na : ¬ IsMulCommutative G)
    (e : G ≃* StatedProj H) (root : HasRoot H)
    (order : Dense G (Fintype.card I) (Nat.card K)) : Covered G := by
  let := Fintype.ofFinite K
  obtain ⟨x,out,low⟩ := root
  let p := e.symm.toMonoidHom.comp (projection H)
  have eq : p.ker = (StatedScalars I K).subgroupOf H := by
    rw [← QuotientGroup.ker_mk' ((StatedScalars I K).subgroupOf H)]
    ext a
    simp only [p,projection,MonoidHom.mem_ker,MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom,EmbeddingLike.map_eq_one_iff]
  refine Constituent.cover (ρ:=action H) (π:=p) na (e.symm.surjective.comp (onto H))
    ?_ ?_ (x:=x) ?_ ?_ ?_
  · rw [eq]
    have a := scalar_kernel H
    rwa [projection,QuotientGroup.ker_mk'] at a
  · rw [(action H).ker_eq_bot_iff.mpr (faithful H)]
    exact bot_le
  · intro hx
    have h := MonoidHom.mem_ker.mpr hx
    rw [eq] at h
    exact out h
  · rw [displacement]
    exact_mod_cast low
  · rw [Module.finrank_pi,← Nat.card_eq_fintype_card (α:=K)]
    exact order

theorem covered [Fintype G] [IsSimpleGroup G] [Finite K] [Nonempty I]
    (na : ¬ IsMulCommutative G) (e : G ≃* StatedProj H)
    (large : LowDegree.limit < Fintype.card I →
      HasRoot H ∧ Dense G (Fintype.card I) (Nat.card K)) : Covered G := by
  rcases le_or_gt (Fintype.card I) LowDegree.limit with lo|hi
  · exact Or.inr (LowDegree.Bounded.transfer e.symm (projective H lo))
  exact of_model na e (large hi).1 (large hi).2

end BabaiDiameter.Stated
