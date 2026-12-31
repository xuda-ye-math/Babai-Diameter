import BabaiDiameter.LogLog.Statement
import BabaiDiameter.LogLog.Dyadic
import BabaiDiameter.Foundations.Displacement

/-! Normalization of an arbitrary generating set and selection of large examples.
We fix the slow parameter before choosing the example. This allows any prescribed
lower cutoff on the order scale, independently in every fibre. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog
open Real Subgroup

theorem normalize {G : Type*} [Group G] [Finite G] {S : Set G}
    (gen : closure S = ⊤) :
    ∃ A : Finset G, Admissible A ∧ SimpleGraph.mulCayley (A : Set G) = SimpleGraph.mulCayley S := by
  classical
  let T := {x : G | x = 1 ∨ x ∈ S ∨ x⁻¹ ∈ S}
  obtain ⟨A,hA⟩ := T.toFinite.exists_finset_coe
  have mem (x : G) : x ∈ A ↔ x = 1 ∨ x ∈ S ∨ x⁻¹ ∈ S := by
    change x ∈ (A : Set G) ↔ x ∈ T
    rw [hA]
  have sub : S ⊆ (A : Set G) := fun x hx => (mem x).mpr (.inr (.inl hx))
  refine ⟨A,⟨(mem 1).mpr (.inl rfl),?_,top_unique (gen.ge.trans (closure_mono sub))⟩,?_⟩
  · intro x h
    rw [mem,inv_inv]
    rcases (mem x).mp h with rfl|h|h
    · exact .inl inv_one
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  ext x y
  rw [SimpleGraph.mulCayley_adj,SimpleGraph.mulCayley_adj]
  refine and_congr_right fun ne => ?_
  simp only [Finset.mem_coe,mem,inv_mul_eq_one,ne,Ne.symm ne,mul_inv_rev,inv_inv, false_or]
  tauto

/-- A concrete marked nonabelian simple group in the indexed branch. -/
structure Mark where
  G : Type
  [group : Group G]
  [finite : Fintype G]
  [simple : IsSimpleGroup G]
  index : TauCeti.ValidLieTypeIndex
  model : Nonempty (G ≃* index.Group)
  na : ¬ IsMulCommutative G
  A : Finset G
  good : Admissible A

attribute [instance] Mark.group Mark.finite Mark.simple

namespace Mark

variable (a : Mark)

def X : ℕ := scale (Nat.card a.G)
def W : ℕ := bits a.X
def Y : ℕ := envelope a.W
def ℓ : ℝ := log a.W
def d : ℕ := (SimpleGraph.mulCayley (a.A : Set a.G)).diam

theorem x_ge : 3 ≤ (a.X : ℝ) := le_scale a.na
theorem w_ge : 2 < (a.W : ℝ) := bits_pos a.x_ge
theorem w_pos : 0 < (a.W : ℝ) := by linarith [a.w_ge]
theorem ell_pos : 0 < a.ℓ := log_pos (by linarith [a.w_ge])
theorem card_le : log (Nat.card a.G : ℝ) ≤ a.X := Nat.le_ceil _
theorem section_le {Q : Type*} (h : Nat.card Q ≤ Nat.card a.G) (p : 0 < Nat.card Q) :
    log (Nat.card Q : ℝ) ≤ a.X :=
  (log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr h)).trans a.card_le
theorem X_lt : (a.X : ℝ) < a.Y * log 2 := envelope_slack a.x_ge
theorem diameter_pos : 0 < (a.d : ℝ) := (diam_range a.good.generates).1
theorem log_d_lt : log (a.d : ℝ) < a.X :=
  (log_lt_log a.diameter_pos (Nat.cast_lt.mpr (diam_range a.good.generates).2)).trans_le a.card_le
theorem w_height : (a.W : ℝ) * a.ℓ ≤ conversion * height a.X := bits_height a.x_ge

end Mark

theorem exists_mark (bad : ¬ IndexedDiameter) {C : ℝ} (hc : 0 < C) :
    ∃ a : Mark, C * height a.X < log (a.d : ℝ) := by
  classical
  by_contra! h
  apply bad
  refine ⟨C,hc,?_⟩
  intro i f si na S gen
  obtain ⟨A,g,eq⟩ := normalize gen
  let _ := Fintype.ofFinite i.Group
  let a : Mark := { G := i.Group, index := i, model := ⟨MulEquiv.refl _⟩, na := na, A := A, good := g }
  rw [← eq]
  exact (log_le_iff_le_exp (diam_range g.generates).1).mp (h a)

theorem choose_large (bad : ¬ IndexedDiameter) (B K : ℝ) (hk : 0 < K) :
    ∃ a : Mark, B < a.ℓ ∧ K * a.W * a.ℓ < log (a.d : ℝ) := by
  let T := exp (exp B)
  have p := loglog_pos (X:=3) le_rfl
  obtain ⟨a,h⟩ := exists_mark bad (C:=max (T / log (log 3)) (K * conversion))
    (lt_max_of_lt_right (mul_pos hk conversion_pos))
  have q := height_min a.x_ge
  have r := height_pos a.x_ge
  have t : T < (a.X : ℝ) := calc
    T = (T / log (log 3)) * log (log 3) := (div_mul_cancel₀ _ p.ne').symm
    _ ≤ _ := mul_le_mul (le_max_left _ (K * conversion)) q p.le
      ((mul_pos hk conversion_pos).le.trans (le_max_right ..))
    _ < (a.X : ℝ) := h.trans a.log_d_lt
  refine ⟨a,?_,?_⟩
  · apply (lt_log_iff_exp_lt a.w_pos).mpr
    have hlog := (lt_log_iff_exp_lt (lt_trans (exp_pos _) t)).mpr t
    change exp B < (bits a.X : ℝ)
    linarith [bits_lower a.x_ge]
  rw [mul_assoc]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left a.w_height hk.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) r.le)) h

end BabaiDiameter.LogLog
