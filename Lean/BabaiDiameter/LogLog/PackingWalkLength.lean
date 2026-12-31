import BabaiDiameter.LogLog.PackingWalkProduct

/-! Support and word costs of the iterated commutator construction. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

variable {G : Type} [Group G] {X : Finset G} {R : ℝ} {μ : Law G}

private theorem copies_mem {W : Subgroup G} [W.Normal] {s : G} (mem : s ∈ W)
    (rp : 0 ≤ R) (sub : μ.support ⊆ ball X R) (len : s ∈ ball X (8*R)) (k : ℕ) :
    ∀ y ∈ (copies μ s k).support, y ∈ ball X (k*(10*R)) ∧ y ∈ W := by
  induction k with
  | zero =>
    intro y hy
    simp only [copies,Law.support_pure,mem_singleton] at hy
    exact hy.symm ▸ ⟨one_ball _ _,W.one_mem⟩
  | succ k ih =>
    intro y hy
    rw [copies,Law.mem_support_bind] at hy
    obtain ⟨x,hx,h⟩ := hy
    obtain ⟨g,hg,rfl⟩ := Law.mem_support_map.mp h
    obtain ⟨lx,mx⟩ := ih x hx
    have cost : twist s g ∈ ball X (10*R) :=
      ball_mono (by linarith only [rp])
        (mem_ball_mul (by positivity) rp (mem_ball_mul rp (by positivity) (sub hg) len)
          (mem_ball_inv (sub hg)))
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact ⟨mem_ball_mul (by positivity) (by positivity) cost lx,
      W.mul_mem (Subgroup.Normal.conj_mem s mem g) mx⟩

private theorem promote_mem {s : G} {i : ℕ} (rp : 0 ≤ R)
    (sub : μ.support ⊆ ball X R) (len : s ∈ ball X R)
    (mem : s ∈ Layers.term (⊤ : Subgroup G) i) :
    ∀ y ∈ (promote μ s).support, y ∈ ball X (R*128) ∧
      y ∈ Layers.term (⊤ : Subgroup G) (i+1) := by
  intro y hy
  obtain ⟨g,hg,h⟩ := Law.mem_support_bind.mp hy
  have l : twist s g ∈ ball X (R+R+R) := mem_ball_mul (by positivity) rp
    (mem_ball_mul rp rp (sub hg) len) (mem_ball_inv (sub hg))
  have cost : ⁅s,twist s g⁆ ∈ ball X (8*R) := by
    rw [commutatorElement_def]
    have lv := add_nonneg (add_nonneg rp rp) rp
    exact ball_mono (by linarith only [rp]) (mem_ball_mul (by positivity) lv
      (mem_ball_mul (by positivity) rp (mem_ball_mul rp lv len l) (mem_ball_inv len))
      (mem_ball_inv l))
  have cm : ⁅s,twist s g⁆ ∈ Layers.term (⊤ : Subgroup G) (i+1) :=
    Subgroup.commutator_mem_commutator mem (Subgroup.Normal.conj_mem s mem g)
  obtain ⟨ly,my⟩ := copies_mem cm rp sub cost 10 y h
  exact ⟨ball_mono (by norm_num; linarith only [rp]) ly,my⟩

theorem rounds_mem (rp : 0 ≤ R) (sub : μ.support ⊆ ball X R) (t : ℕ) :
    ∀ y ∈ (rounds μ t).support, y ∈ ball X (R*128^t) ∧
      y ∈ Layers.term (⊤ : Subgroup G) t := by
  induction t with
  | zero =>
    rw [rounds,pow_zero,mul_one,Layers.zero]
    exact fun _ h => ⟨sub h,Subgroup.mem_top _⟩
  | succ i ih =>
    intro y hy
    rw [rounds,Law.mem_support_bind] at hy
    obtain ⟨s,hs,h⟩ := hy
    obtain ⟨ls,ms⟩ := ih s hs
    have hi : R ≤ R*128^i := le_mul_of_one_le_right rp (one_le_pow₀ (by norm_num))
    rw [pow_succ,← mul_assoc]
    exact promote_mem (rp.trans hi) (sub.trans (ball_mono hi)) ls ms _ h

end BabaiDiameter.LogLog.Packing
