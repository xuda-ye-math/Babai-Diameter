import Mathlib.GroupTheory.Exponent

/-! A short positive word realizing the order of a character. At each stage
we retain a length bound for all powers of the current character value. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo

variable {G K : Type*} [Group G] [CommGroup K] {S : Set G} {χ : G →* K} {J : ℕ}

theorem merge_orders {x y : K} (hx : 0 < orderOf x) (hy : 0 < orderOf y) :
    ∃ a b : ℕ, orderOf (x^a * y^b) = Nat.lcm (orderOf x) (orderOf y) :=
  ⟨_,_,(Commute.all x y).orderOf_mul_pow_eq_lcm hx.ne' hy.ne'⟩

theorem scalar_powers (pos : ∀ g ∈ S, 1 ≤ orderOf (χ g)) (r : ℕ) :
    ∃ x : K, 0 < orderOf x ∧ (∀ g ∈ S, orderOf (χ g) ≤ r → orderOf (χ g) ∣ orderOf x) ∧
      ∀ j : ℕ, ∃ w : List G, (∀ g ∈ w, g ∈ S) ∧ w.length ≤ r^2 ∧ χ w.prod = x^j := by
  induction r with
  | zero =>
    refine ⟨1,by simp,?_,fun j => ⟨[],by simp⟩⟩
    intro g hg le
    have := pos g hg
    omega
  | succ r ih =>
    obtain ⟨x,hx,prev,words⟩ := ih
    by_cases ex : ∃ s ∈ S, orderOf (χ s) = r+1
    · obtain ⟨s,hs,eq⟩ := ex
      obtain ⟨a,b,m⟩ := merge_orders hx (pos s hs)
      refine ⟨x^a * (χ s)^b, m.symm ▸ Nat.lcm_pos hx (pos s hs),?_,?_⟩
      · intro g hg le
        rw [m]
        by_cases e : orderOf (χ g) = r+1
        · rw [← eq] at e
          rw [e]
          exact Nat.dvd_lcm_right _ _
        · exact (prev g hg (by omega)).trans (Nat.dvd_lcm_left _ _)
      · intro j
        obtain ⟨w,letters,len,value⟩ := words (a*j)
        let k := b*j % orderOf (χ s)
        have small : k < r+1 := eq ▸ Nat.mod_lt _ (pos s hs)
        refine ⟨w ++ List.replicate k s,?_,?_,?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with h | h
          · exact letters g h
          · exact (List.mem_replicate.mp h).2.symm ▸ hs
        · rw [List.length_append,List.length_replicate]
          rw [pow_two] at len
          rw [pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
          omega
        · rw [List.prod_append,List.prod_replicate,map_mul,value,map_pow,mul_pow,
            ← pow_mul,← pow_mul]
          exact congrArg _ (pow_mod_orderOf (χ s) (b*j))
    · refine ⟨x,hx,?_,?_⟩
      · intro g hg le
        have ne : orderOf (χ g) ≠ r+1 := fun e => ex ⟨g,hg,e⟩
        exact prev g hg (by omega)
      · intro j
        obtain ⟨w,h,len,v⟩ := words j
        exact ⟨w,h,len.trans (Nat.pow_le_pow_left (Nat.le_succ _) _),v⟩

theorem scalar_order (gen : Subgroup.closure S = ⊤)
    (orders : ∀ g ∈ S, 1 ≤ orderOf (χ g) ∧ orderOf (χ g) ≤ J) :
    ∃ w : List G, (∀ g ∈ w, g ∈ S) ∧ w.length ≤ J^2 ∧
      ∀ g, χ g ^ orderOf (χ w.prod) = 1 := by
  obtain ⟨x,_,d,words⟩ := scalar_powers (χ:=χ) (fun g hg => (orders g hg).1) J
  obtain ⟨w,letters,len,v⟩ := words 1
  rw [pow_one] at v
  refine ⟨w,letters,len,?_⟩
  rw [v]
  intro g
  have mem : g ∈ Subgroup.closure S := by rw [gen]; trivial
  induction mem using Subgroup.closure_induction with
  | mem a ha => exact orderOf_dvd_iff_pow_eq_one.mp (d a ha (orders a ha).2)
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul,mul_pow,ha,hb,one_mul]
  | inv a _ ha => rw [map_inv,inv_pow,ha,inv_one]

end BabaiDiameter.LogLog.Cyclo
