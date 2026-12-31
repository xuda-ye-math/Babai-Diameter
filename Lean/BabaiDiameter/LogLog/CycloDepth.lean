import BabaiDiameter.LogLog.CycloTopDifference

/-! Joint nilpotence length by dimension descent on the images of letters. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo.Joint
open Module

variable {E G : Type*} [AddCommGroup E] [Module ℂ E]
  {W : Submodule ℂ E} {M : G → Module.End ℂ E} {h : ℕ}

def Stable (W : Submodule ℂ E) (M : G → Module.End ℂ E) : Prop :=
  ∀ g, ∀ x ∈ W, M g x ∈ W

def Nil (W : Submodule ℂ E) (M : G → Module.End ℂ E) : Prop :=
  ∀ g, ∃ k : ℕ, ∀ x ∈ W, ((M g)^k) x = 0

structure Depth (W : Submodule ℂ E) (M : G → Module.End ℂ E) (h : ℕ) : Prop where
  pos : 1 ≤ h
  le : h ≤ finrank ℂ E
  vanish : ∀ x ∈ W, ∀ w : List G, h ≤ w.length → (w.map M).prod x = 0
  last : ∃ x ∈ W, ∃ w : List G, w.length = h-1 ∧ (w.map M).prod x ≠ 0

theorem proper_image (st : Stable W M) (nil : Nil W M) (ne : W ≠ ⊥) (s : G) :
    W.map (M s) < W := by
  refine lt_of_le_not_ge (Submodule.map_le_iff_le_comap.mpr (st s)) ?_
  intro onto
  have lifts (k : ℕ) : ∀ x ∈ W, ∃ y ∈ W, ((M s)^k) y = x := by
    induction k with
    | zero => exact fun x hx => ⟨x,hx,by simp⟩
    | succ k ih =>
      intro x hx
      obtain ⟨u,hu,eq⟩ := Submodule.mem_map.mp (onto hx)
      obtain ⟨y,hy,eq'⟩ := ih u hu
      exact ⟨y,hy,by rw [pow_succ',mul_apply_eq_comp,eq',eq]⟩
  obtain ⟨x,hx,nz⟩ := (Submodule.ne_bot_iff _).mp ne
  obtain ⟨k,zero⟩ := nil s
  obtain ⟨y,hy,eq⟩ := lifts k x hx
  exact nz (eq.symm.trans (zero y hy))

theorem product_length [FiniteDimensional ℂ E] (comm : ∀ g k, Commute (M g) (M k))
    (st : Stable W M) (nil : Nil W M) (w : List G) (x : E) (hx : x ∈ W)
    (nz : (w.map M).prod x ≠ 0) : w.length < finrank ℂ W := by
  have ne : W ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x,hx,by
    intro h
    exact nz (by rw [h,map_zero])⟩
  induction w generalizing W x with
  | nil => exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp ne)
  | cons s w ih =>
    have cp : Commute (M s) (w.map M).prod := by
      apply Commute.list_prod_right
      intro a ha
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp ha
      exact comm s g
    rw [List.map_cons,List.prod_cons,cp.eq,mul_apply_eq_comp] at nz
    have sm := proper_image st nil ne s
    have st' : Stable (W.map (M s)) M := by
      intro g y hy
      obtain ⟨t,ht,rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨M g t,st g t ht,congrFun (congrArg DFunLike.coe (comm s g).eq) t⟩
    have nil' : Nil (W.map (M s)) M := by
      intro g
      obtain ⟨k,zero⟩ := nil g
      exact ⟨k,fun y hy => zero _ (sm.le hy)⟩
    have ne' : W.map (M s) ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
      ⟨M s x,Submodule.mem_map_of_mem hx,fun h => nz (by rw [h,map_zero])⟩
    have lt := ih st' nil' _ (Submodule.mem_map_of_mem hx) nz ne'
    exact Nat.lt_of_le_of_lt lt (Submodule.finrank_lt_finrank_of_lt sm)

theorem depth_exists [FiniteDimensional ℂ E] (comm : ∀ g k, Commute (M g) (M k))
    (st : Stable W M) (nil : Nil W M) (ne : W ≠ ⊥) : ∃ h, Depth W M h := by
  classical
  let p (k : ℕ) := ∃ x ∈ W, ∃ w : List G, w.length = k ∧ (w.map M).prod x ≠ 0
  obtain ⟨x,hx,nz⟩ := (Submodule.ne_bot_iff _).mp ne
  have zero : p 0 := ⟨x,hx,[],rfl,nz⟩
  let m := Nat.findGreatest p (finrank ℂ W)
  have top : p m := Nat.findGreatest_spec (Nat.zero_le _) zero
  obtain ⟨y,hy,w,len,prod⟩ := top
  have le := (product_length comm st nil w y hy prod).trans_le W.finrank_le
  rw [len] at le
  refine ⟨m+1,by omega,le,?_,y,hy,w,len,prod⟩
  intro t ht v hv
  by_contra bad
  have max : v.length ≤ m := Nat.le_findGreatest
    (product_length comm st nil v t ht bad).le ⟨t,ht,v,rfl,bad⟩
  omega

end BabaiDiameter.LogLog.Cyclo.Joint
