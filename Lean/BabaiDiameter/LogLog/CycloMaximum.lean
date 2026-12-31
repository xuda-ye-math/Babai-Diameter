import BabaiDiameter.LogLog.CycloJointData

/-! Choose a joint character maximizing the product of order and depth. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo.Joint
open Module.End

variable {E G : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  {U : G →* Module.End ℂ E} {μ : G → ℂ} {h : ℕ}
  {D Z n : ℕ} {S : Set G}
  {ν : G → ℂ} {m k : ℕ}

def Covers (U : G →* Module.End ℂ E) (S : Set G) (D n h : ℕ) : Prop :=
  ∀ ν, space U ν ≠ ⊥ → ∃ m k, Data U S D ν m k ∧ m*k ≤ n*h

theorem Data.order (d : Data U S D ν m k) (b : G) :
    1 ≤ orderOf (ν b) ∧ orderOf (ν b) ≤ m := by
  have dvd := orderOf_dvd_iff_pow_eq_one.mpr (d.power b)
  exact ⟨Nat.pos_of_dvd_of_pos dvd d.hn,Nat.le_of_dvd d.hn dvd⟩

theorem Data.depth_bound (d : Data U S D ν m k) (cost : m*k ≤ n*h)
    {b : G} (eq : orderOf (ν b) = n) : k ≤ h ∧ (k = h → m = n) := by
  obtain ⟨pos,le⟩ := d.order b
  rw [eq] at pos le
  refine ⟨Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ le).trans cost) pos,?_⟩
  rintro rfl
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right cost d.dep.pos) le

variable [FiniteDimensional ℂ E]

theorem space_exists [Nontrivial E] (comm : ∀ g k, Commute (U g) (U k)) :
    ∃ μ, space U μ ≠ ⊥ := by
  by_contra! all
  have top := span_spaces comm
  have low : (⊤ : Submodule ℂ E) ≤ ⊥ := top ▸ iSup_le (fun μ => (all μ).le)
  exact top_ne_bot (le_antisymm low le_top)

theorem strongest [Nontrivial E] (d2 : 2 ≤ D) (large : 10^10 ≤ Z) (small : D^1000 ≤ Z)
    (dim : Module.finrank ℂ E ≤ 2*Z)
    (gen : Subgroup.closure S = ⊤) (comm : ∀ g k, Commute (U g) (U k))
    (freq : Frequencies D Z S U) :
    ∃ μ n h, Data U S D μ n h ∧ Covers U S D n h := by
  classical
  have some_data (ν : G → ℂ) (ne : space U ν ≠ ⊥) : ∃ m k, Data U S D ν m k := by
    obtain ⟨k,dep⟩ := joint_depth comm ne
    obtain ⟨m,d⟩ := build_data d2 large small dim gen comm freq dep
    exact ⟨m,k,d⟩
  let p (a : ℕ) := ∃ ν m k, Data U S D ν m k ∧ m*k = a
  obtain ⟨θ,ne⟩ := space_exists comm
  obtain ⟨a,b,d⟩ := some_data θ ne
  have start : p (a*b) := ⟨θ,a,b,d,rfl⟩
  obtain ⟨μ,n,h,picked,largest⟩ := Nat.findGreatest_spec (Nat.mul_le_mul d.top d.hd) start
  refine ⟨μ,n,h,picked,?_⟩
  intro ν ne
  obtain ⟨m,k,d⟩ := some_data ν ne
  refine ⟨m,k,d,?_⟩
  rw [largest]
  exact Nat.le_findGreatest (Nat.mul_le_mul d.top d.hd) ⟨ν,m,k,d,rfl⟩

end BabaiDiameter.LogLog.Cyclo.Joint
