import BabaiDiameter.Stated.Permutation

/-! Small even permutations and their diagonal actions on orthogonal direct sums. -/
set_option autoImplicit false
namespace BabaiDiameter.Stated
open CFSG.Open Matrix Module Carriers
open Real (log log_le_log log_nonneg log_pow)
variable {G K I : Type} [Group G] [Field K] [Fintype I] [DecidableEq I]
  {H : Subgroup (GL I K)}

open Equiv
open scoped commutatorElement

theorem small_cycle {n : ℕ} (hn : 3 ≤ n) :
    ∃ a b : Perm (Fin n), ⁅a,b⁆ ≠ 1 ∧ (⁅a,b⁆).support.card ≤ 8 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have jk : j ≠ k := by simp [j,k]
  have ik : i ≠ k := by simp [i,k]
  let a := swap i j
  let b := swap j k
  refine ⟨a,b,?_,?_⟩
  · intro eq
    have t := DFunLike.congr_fun (commutatorElement_eq_one_iff_mul_comm.mp eq) i
    simp [a,b,Perm.mul_apply,swap_apply_of_ne_of_ne ij ik,jk] at t
  · have u := Perm.card_support_mul_le (a*b*a⁻¹) b⁻¹
    have v := Perm.card_support_mul_le (a*b) a⁻¹
    have w := Perm.card_support_mul_le a b
    rw [Perm.support_inv] at u v
    have l : a.support.card = 2 := Perm.card_support_swap ij
    have r : b.support.card = 2 := Perm.card_support_swap jk
    rw [commutatorElement_def]
    omega

variable {J : Type} [Fintype J] [DecidableEq J]

theorem support_sum (s : Perm I) (t : Perm J) :
    (s.sumCongr t).support.card = s.support.card + t.support.card := by
  have eq : (s.sumCongr t).support = s.support.disjSum t.support := by
    ext k
    cases k <;> simp [Perm.mem_support]
  rw [eq,Finset.card_disjSum]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem sum_ne {s : Perm I} (ne : s ≠ 1) (t : Perm J) : s.sumCongr t ≠ 1 := by
  intro eq
  apply ne
  apply Perm.ext
  intro i
  exact Sum.inl.inj (DFunLike.congr_fun eq (Sum.inl i))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem comm_sum (s t : Perm I) (a b : Perm J) :
    (⁅s,t⁆).sumCongr ⁅a,b⁆ = ⁅s.sumCongr a,t.sumCongr b⁆ :=
  map_commutatorElement (Perm.sumCongrHom I J) (s,a) (t,b)

end BabaiDiameter.Stated
