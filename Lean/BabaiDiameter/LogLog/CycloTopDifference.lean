import BabaiDiameter.LogLog.CycloTopProduct

/-! Finite differences at the top of the filtration by product length. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo.Joint
open Finset

variable {E G : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  {M : G → Module.End ℂ E} {B : E →ₗ[ℂ] ℂ} {x : E} {S : Set G} {n : ℕ}

theorem top_difference (law : ProductLaw M) (comm : ∀ g k, Commute (M g) (M k))
    (n : ℕ) (g : G) (w : List G) (m : ℕ) (le : m ≤ w.length) (ann : Vanishes M B x m) :
    difference n g w (fun t => B ((M t^m) x)) =
      if m = w.length then m.factorial • B ((w.map (fun s => M (s^n))).prod x) else 0 := by
  induction w generalizing m B with
  | nil =>
    have : m = 0 := by simpa using le
    subst m
    change B ((M g^0) x) = _
    simp
  | cons s w ih =>
    rw [difference,AddMonoidHom.comp_apply,top_step law comm ann,map_sum]
    have lower (k : ℕ) (hk : k < w.length) (km : k < m) :
        difference n g w (m.choose k • fun t => (B.comp (M (s^n)^(m-k))) ((M t^k) x)) = 0 := by
      rw [map_nsmul,ih k hk.le (ann.prefixPow km.le _),ite_eq_right hk.ne,smul_zero]
    rw [List.length_cons] at le ⊢
    by_cases e : m = w.length+1
    · rw [ite_eq_left e,sum_eq_single_of_mem w.length (mem_range.mpr (by omega))]
      · subst m
        rw [map_nsmul,ih _ le_rfl (ann.prefixPow (Nat.le_succ _) _),ite_eq_left rfl,
          Nat.add_sub_cancel_left,pow_one,Nat.choose_succ_self_right,List.map_cons,
          List.prod_cons,mul_apply_eq_comp,LinearMap.comp_apply,smul_smul,Nat.factorial_succ]
      · intro k hk ne
        have l := mem_range.mp hk
        exact lower k (by omega) l
    · rw [ite_eq_right e]
      refine sum_eq_zero fun k hk => lower k ?_ (mem_range.mp hk)
      have := mem_range.mp hk
      omega

theorem top_letters (gen : Subgroup.closure S = ⊤) (law : ProductLaw M) (pos : 1 ≤ n)
    (w : List G) (ann : Vanishes M B x w.length) (ne : B ((w.map M).prod x) ≠ 0) :
    ∃ u : List G, (∀ s ∈ u, s ∈ S) ∧ u.length = w.length ∧
      B ((u.map (fun s => M (s^n))).prod x) ≠ 0 := by
  induction w generalizing B with
  | nil => exact ⟨[],by simp,rfl,ne⟩
  | cons t w ih =>
    let F (s : G) := B (M s ((w.map M).prod x))
    have add (g k : G) : F (g*k) = F g + F k := by
      have e := ann (g::k::w) (by simp)
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
        mul_apply_eq_comp,mul_apply_eq_comp] at e
      unfold F
      rw [law,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,mul_apply_eq_comp,e,add_zero]
    have nz : 1 * F t * 1 ≠ 0 := by rw [one_mul,mul_one]; exact ne
    obtain ⟨s,hs,ns⟩ := generator_factor gen add nz
    rw [one_mul,mul_one] at ns
    have pow : F (s^n) ≠ 0 := by
      rw [log_pow add,nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ns
    obtain ⟨u,letters,len,nu⟩ := ih (ann.prepend (s^n)) pow
    refine ⟨s::u,?_,by simp [len],nu⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact hs
    · exact letters _ hm

end BabaiDiameter.LogLog.Cyclo.Joint
