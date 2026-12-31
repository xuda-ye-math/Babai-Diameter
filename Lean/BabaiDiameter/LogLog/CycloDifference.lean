import BabaiDiameter.LogLog.CycloGenerator
import Mathlib.Data.Nat.Choose.Sum

/-! Polarization by iterated finite differences in generator directions. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo
open Finset

variable {G R : Type*} [Group G] [Ring R] {S : Set G} {N : G → R}

def step (n : ℕ) (s : G) : (G → R) →+ (G → R) where
  toFun f g := f (s^n * g) - f g
  map_zero' := by ext g; simp
  map_add' f h := by ext g; simp [add_sub_add_comm]

def difference (n : ℕ) (g : G) : List G → (G → R) →+ R
  | [] => { toFun := fun f => f g, map_zero' := rfl, map_add' := fun _ _ => rfl }
  | s::w => (difference n g w).comp (step n s)

theorem difference_word {K : Type*} [CommGroup K] {χ : G →* K} {n : ℕ} {g : G} {w : List G}
    (power : ∀ t, χ t ^ n = 1) (letters : ∀ s ∈ w, s ∈ S)
    {f : G → R} (nz : difference n g w f ≠ 0) :
    ∃ u : List G, (∀ s ∈ u, s ∈ S) ∧ u.length ≤ n * w.length ∧
      χ u.prod = 1 ∧
      f (u.prod * g) ≠ 0 := by
  induction w generalizing f with
  | nil =>
    change f g ≠ 0 at nz
    exact ⟨[],by simp,by simp,by simp,by simpa⟩
  | cons s w ih =>
    change difference n g w (fun t => f (s^n * t) - f t) ≠ 0 at nz
    obtain ⟨u,mem,len,value,ne⟩ := ih (fun a ha => letters a (by simp [ha])) nz
    rw [List.length_cons,Nat.mul_succ]
    by_cases h : f (u.prod * g) = 0
    · refine ⟨List.replicate n s ++ u,?_,?_,?_,?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact (List.mem_replicate.mp h).2.symm ▸ letters s (by simp)
        · exact mem _ h
      · rw [List.length_append,List.length_replicate]
        omega
      · rw [List.prod_append,List.prod_replicate,map_mul,map_pow,power,value,one_mul]
      · rw [List.prod_append,List.prod_replicate,mul_assoc]
        rwa [h,sub_zero] at ne
    · exact ⟨u,mem,by omega,value,h⟩

end BabaiDiameter.LogLog.Cyclo
