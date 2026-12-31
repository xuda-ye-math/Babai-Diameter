import BabaiDiameter.LogLog.BridgeCloseCertificate

/-! Short conjugator lists and the two centralizer assertions at each road center. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix Subgroup Layers Vtlean.NonVN
open scoped Classical

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

structure Allowed (x : Stage s) (k : ℕ) (F : Finset x.f.Q) : Prop where
  one : 1 ∈ F
  short : F ⊆ x.balls.sets k
  size : (F.card:ℝ) ≤ (2:ℝ)^k

def Test (x : Stage s) (E : Finset x.f.Q) : Prop :=
  ∀ z ∈ x.f.V.sets ((s.P:ℝ)^6),
    z ∈ centralizer (residual s.B (Subgroup.closure (E:Set x.f.Q)) : Set x.f.Q) → z = 1

def Runs (a : Active x) (i : ℕ) : Prop :=
  ∀ F : Finset x.f.Q, Allowed x (a.N.m-i+1) F → Test x (a.p.table i F (4/5))

theorem Allowed.single (x : Stage s) (k : ℕ) : Allowed x k {1} := by
  refine ⟨Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr
    (x.balls.one (Nat.cast_nonneg k)),?_⟩
  rw [Finset.card_singleton,Nat.cast_one]
  exact one_le_pow₀ (by norm_num)

theorem Allowed.shift {k : ℕ} {F : Finset x.f.Q} (h : Allowed x k F)
    {t : x.f.Q} (ht : t ∈ x.balls.sets 1) :
    Allowed x (k+1) (F ∪ F.image (fun a => a*t)) := by
  refine ⟨Finset.mem_union_left _ h.one,?_,?_⟩
  · rw [Nat.cast_succ]
    intro a ha
    rcases Finset.mem_union.mp ha with u|u
    · exact x.balls.mono (le_add_of_nonneg_right zero_le_one) (h.short u)
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp u
      exact x.balls.mul (Nat.cast_nonneg k) zero_le_one (h.short hb) ht
  · apply (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
    rw [Nat.cast_add,pow_succ',two_mul]
    exact add_le_add h.size ((Nat.cast_le.mpr Finset.card_image_le).trans h.size)

theorem Test.detect {E : Finset x.f.Q} (test : Test x E) {z : x.f.Q}
    (hz : z ∈ x.f.V.sets ((s.P:ℝ)^6)) (comm : ∀ u ∈ E, Commute z u) : z = 1 := by
  have hc : z ∈ centralizer (Subgroup.closure (E:Set x.f.Q) : Set x.f.Q) := by
    rw [centralizer_closure]
    exact mem_centralizer_iff.mpr fun u hu => (comm u hu).symm.eq
  exact test z hz (mem_centralizer_iff.mpr fun u hu =>
    mem_centralizer_iff.mp hc u (residual_le s.B _ hu))

variable (a : Active x)

theorem mem_at {g : x.f.Q} {t : ℝ} :
    g ∈ x.balls.sets t ↔ ‖a.U g (a.v x.v)-a.v x.v‖ ≤ t := by
  rw [a.motion_eq]
  exact mem_motion

theorem words {i : ℕ} (hi : i ≤ a.N.m) {F : Finset x.f.Q} (one : 1 ∈ F)
    {c l : ℝ} (hc : 0 ≤ c) (nn : 0 ≤ l) (room : l ≤ a.N.R^31) :
    ball (a.p.table i F c) l ⊆ x.balls.sets ((s.R:ℝ)^1200) := by
  intro g hg
  rw [a.mem_at,←a.R]
  exact a.p.table_words hi one hc nn room _ hg

theorem words_short (w : World s) {i : ℕ} (hi : i ≤ a.N.m)
    {F : Finset x.f.Q} (one : 1 ∈ F) {c : ℝ} (hc : 0 ≤ c) :
    ball (a.p.table i F c) (8*s.W^5) ⊆ x.balls.sets ((s.R:ℝ)^1200) :=
  a.words hi one hc (mul_nonneg (by norm_num) (pow_nonneg s.Wp.le _))
    (a.room w.large).2.2.2.2.1

theorem short_table (w : World s) {i : ℕ} (hi : i ≤ a.N.m)
    {F : Finset x.f.Q} (one : 1 ∈ F) {c : ℝ} (hc : 0 ≤ c) :
    a.p.table i F c ⊆ x.balls.sets ((s.R:ℝ)^1200) :=
  (subset_ball (one_le_two.trans (Internal.two s))).trans (a.words_short w hi one hc)

theorem short_two (w : World s) {i : ℕ} (hi : i ≤ a.N.m)
    {F : Finset x.f.Q} (one : 1 ∈ F) :
    ball (a.p.table i F 1) 2 ⊆ x.balls.sets ((s.R:ℝ)^1200) :=
  (ball_mono (Internal.two s)).trans (a.words_short w hi one zero_le_one)

end BabaiDiameter.LogLog.Bridge.Active
