import BabaiDiameter.LogLog.WeightedColumns

/-! Any nontrivial representation of a perfect central cover gives a faithful
action of its simple quotient on the span of the representing matrices.
The representation of the cover itself may have a nontrivial kernel. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Weighted
open Real Subgroup Module Sections
open scoped commutatorElement
variable {H P : Type} [Group H] [Group P] [Group.IsPerfect H] {d : ℕ}
  {ρ : H →* Matrix (Fin d) (Fin d) ℂ}

theorem conjugation_moves (nt : ∃ g, ρ g ≠ 1) :
    ∃ x y : H, ρ (x*y*x⁻¹) ≠ ρ y := by
  by_contra! fixed
  have k : (⊤ : Subgroup H) ≤ ρ.ker := by
    rw [← Group.IsPerfect.commutator_eq_top,_root_.commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,fixed,← map_mul,mul_inv_cancel,map_one]
  obtain ⟨g,hg⟩ := nt
  exact hg (MonoidHom.mem_ker.mp (k (Subgroup.mem_top _)))

theorem at_least_two (dp : 0 < d) (nt : ∃ g, ρ g ≠ 1) : 2 ≤ d := by
  by_contra bad
  obtain rfl : d = 1 := by omega
  obtain ⟨x,y,ne⟩ := conjugation_moves nt
  have comm : ρ x * ρ y = ρ y * ρ x := by
    ext i j
    simp [Matrix.mul_apply,Subsingleton.elim i 0,Subsingleton.elim j 0,mul_comm]
  apply ne
  rw [map_mul,map_mul,comm,← map_mul,← map_mul,mul_inv_cancel_right]

theorem cover_degree [IsSimpleGroup P] (q : H →* P) (onto : Function.Surjective q)
    (cen : q.ker ≤ Subgroup.center H) (dp : 0 < d) (nt : ∃ g, ρ g ≠ 1) :
    Degree P (d^2) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp dp
  let e := QuotientGroup.quotientKerEquivOfSurjective q onto
  let u := QuotientGroup.lift q.ker (Escape.conjugator ρ) (cen.trans (Escape.center_le ρ))
  let p := u.comp e.symm.toMonoidHom
  have inj : Function.Injective p := by
    apply p.ker_eq_bot_iff.mp
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal p.ker).resolve_right
    intro top
    obtain ⟨x,y,ne⟩ := conjugation_moves nt
    have e1 : p (e (x : H ⧸ q.ker)) = 1 :=
      MonoidHom.mem_ker.mp (top.symm ▸ Subgroup.mem_top _)
    change u (e.symm (e (x : H ⧸ q.ker))) = 1 at e1
    rw [e.symm_apply_apply] at e1
    exact ne ((Escape.central ρ x).mp (MonoidHom.mem_ker.mpr e1) y)
  let B := LinearMap.toMatrixAlgEquiv (finBasis ℂ (Escape.space ρ))
  refine ⟨_,Escape.positive_dim ρ,?_,B.toMonoidHom.comp p,B.injective.comp inj⟩
  simpa only [Fintype.card_fin] using Escape.dim_bound ρ

theorem factor_cost [IsSimpleGroup P] [Finite P] {C : ℝ}
    (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ¬ IsMulCommutative P) (red : ¬ IsAlternatingCopy P ∨ Nat.card P ≤ 60)
    (q : H →* P) (onto : Function.Surjective q) (cen : q.ker ≤ Subgroup.center H)
    (dp : 0 < d) (φ : UnitaryRep H (Fin d)) (nt : ∃ g, φ g ≠ 1) :
    log (Nat.card P) ≤ 100*C*log d ^ 2 := by
  let ρ : H →* Matrix (Fin d) (Fin d) ℂ := MonoidHom.ofClass φ
  have lo := at_least_two (ρ:=ρ) dp nt
  have rep := cover_degree (ρ:=ρ) q onto cen dp nt
  have b := single degree ch na red (show 2 ≤ d^2 by nlinarith) rep
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at b
  linarith only [b,mul_nonneg (zero_le_one.trans ch) (sq_nonneg (log d))]

end BabaiDiameter.LogLog.Weighted
