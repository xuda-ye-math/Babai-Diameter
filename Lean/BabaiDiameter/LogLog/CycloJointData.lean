import BabaiDiameter.LogLog.CycloNormalize

/-! Joint characters, their orders and a short word attaining each joint depth. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo.Joint
open Module.End

variable {E G : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  {U : G →* Module.End ℂ E} {μ : G → ℂ} {h : ℕ}
  {D Z n : ℕ} {S : Set G}

def Frequencies (D Z : ℕ) (S : Set G) (U : G →* Module.End ℂ E) : Prop :=
  ∀ w : List G, (∀ x ∈ w, x ∈ S) → w.length ≤ Z^5 →
      ∃ A : Finset ℂ, A.card ≤ D ∧
        (∀ z ∈ A, 1 ≤ orderOf z ∧ orderOf z ≤ 2*D^2) ∧
        (∀ z, Module.End.HasEigenvalue (U w.prod) z ↔ z ∈ A) ∧
        (∀ z, Module.End.maxGenEigenspace (U w.prod) z ≤ LinearMap.ker ((U w.prod - z • 1)^D))

structure Data (U : G →* Module.End ℂ E) (S : Set G) (D : ℕ) (μ : G → ℂ) (n h : ℕ) : Prop where
  dep : Depth (space U μ) (shift U μ) h
  hn : 1 ≤ n
  top : n ≤ 2*D^2
  hd : h ≤ D
  power : ∀ g, μ g ^ n = 1
  witness : ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.length ≤ D^10 ∧ orderOf (μ w.prod) = n ∧
    ∃ x ∈ space U μ, (shift U μ w.prod ^ (h-1)) x ≠ 0

theorem cast_power {a b m : ℕ} (le : a^m ≤ b) : (a:ℝ)^m ≤ b := by
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr le

theorem letter_orders (large : 10^10 ≤ Z) (freq : Frequencies D Z S U)
    (dep : Depth (space U μ) (shift U μ) h) {χ : G →* ℂˣ}
    (val : ∀ g, (χ g : ℂ) = μ g) (g : G) (hg : g ∈ S) :
    1 ≤ orderOf (χ g) ∧ orderOf (χ g) ≤ 2*D^2 := by
  have zp : 0 < Z := by omega
  obtain ⟨A,_,roots,spec,_⟩ := freq [g] (by simpa)
    (by simpa using (Nat.one_le_pow 5 Z zp))
  rw [List.prod_singleton] at spec
  rw [← orderOf_units,val]
  exact roots _ ((spec _).mp (has_eigen dep g))

theorem shift_bound (freq : Frequencies D Z S U) (dep : Depth (space U μ) (shift U μ) h)
    {w : List G} (mem : ∀ x ∈ w, x ∈ S) (len : w.length ≤ Z^5) :
    1 ≤ orderOf (μ w.prod) ∧ orderOf (μ w.prod) ≤ 2*D^2 ∧
      ∀ x ∈ space U μ, (shift U μ w.prod^D) x = 0 := by
  obtain ⟨A,_,roots,spec,kill⟩ := freq w mem len
  obtain ⟨lo,hi⟩ := roots _ ((spec _).mp (has_eigen dep w.prod))
  exact ⟨lo,hi,fun x hx => kill _ (space_le U μ w.prod hx)⟩

theorem build_data (d2 : 2 ≤ D) (large : 10^10 ≤ Z) (small : D^1000 ≤ Z)
    (dim : Module.finrank ℂ E ≤ 2*Z) (gen : Subgroup.closure S = ⊤)
    (comm : ∀ g k, Commute (U g) (U k)) (freq : Frequencies D Z S U)
    (dep : Depth (space U μ) (shift U μ) h) : ∃ n, Data U S D μ n h := by
  obtain ⟨χ,val⟩ := character dep
  have room : (2*D^2)^2 + 2*D^2*(h-1) ≤ Z^5 := by
    have wide := witness_room d2 (cast_power large) (cast_power small)
      (show (h:ℝ) ≤ 2*(Z:ℝ) by exact_mod_cast dep.le.trans dim)
    exact_mod_cast wide
  obtain ⟨b,letters,len,all⟩ := scalar_order gen (letter_orders large freq dep val)
  have le := len.trans ((Nat.le_add_right _ _).trans room)
  obtain ⟨lo,hi,_⟩ := shift_bound freq dep letters le
  rw [← val,orderOf_units] at lo hi
  obtain ⟨u,mem,short,eq,x,hx,nz⟩ := shift_witness dep gen comm val lo all b.prod
  have both : ∀ t ∈ u ++ b, t ∈ S := by
    intro t ht
    exact (List.mem_append.mp ht).elim (mem t) (letters t)
  have cost : (u ++ b).length ≤ (2*D^2)^2 + 2*D^2*(h-1) := by
    rw [List.length_append,add_comm]
    exact Nat.add_le_add len (short.trans (Nat.mul_le_mul_right _ hi))
  rw [← List.prod_append] at nz
  have hd : h ≤ D := by
    have vanish := (shift_bound freq dep both (cost.trans room)).2.2 x hx
    by_contra bad
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show D ≤ h-1 by omega)
    exact nz (by rw [e,add_comm,pow_add,mul_apply_eq_comp,vanish,map_zero])
  refine ⟨_,dep,lo,hi,hd,?_,u ++ b,both,cost.trans (witness_length d2 hd),?_,x,hx,nz⟩
  · intro g
    rw [← val,← Units.val_pow_eq_pow_val,all]
    rfl
  · rw [← val,orderOf_units,List.prod_append,map_mul,eq,one_mul]

end BabaiDiameter.LogLog.Cyclo.Joint
