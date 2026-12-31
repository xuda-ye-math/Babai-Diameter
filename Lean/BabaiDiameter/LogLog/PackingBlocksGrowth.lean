import BabaiDiameter.LogLog.PackingBlocksCore

/-! Uniform mass and diameter bounds by counting disjoint radial shells. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Light
open Finset Real
open scoped Classical

structure Bounds {I : Type} [Fintype I] (s : Space I) (k d M : ℝ) : Prop where
  big : 10^30 ≤ k
  size : (Fintype.card I : ℝ) ≤ d
  mb : k^1000 ≤ M
  low : ∀ i, i ∉ s.H → s.p.pr (fun j => s.ρ i j ≤ 1/k^81) ≤ 8*k^4/d

structure Regular (a : Scale) (k d : ℝ) : Prop where
  rn : 0 ≤ a.r
  edge : a.r ≤ a.ξ
  small : a.ξ ≤ 2/k^200
  min : 1/(2*k^50*d) ≤ a.q
  max : a.q ≤ 2/k^50/d

variable {I : Type} [Fintype I] {s : Space I} {k d M : ℝ} {a b : Scale} {i j : I}

theorem Bounds.dpos (h : Bounds s k d M) : 0 < d :=
  lt_of_lt_of_le (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr s.p.nonempty)) h.size

theorem Bounds.kbig (h : Bounds s k d M) : 1000 ≤ k :=
  le_trans (by norm_num) h.big

theorem Bounds.kone (h : Bounds s k d M) : 1 ≤ k :=
  le_trans (by norm_num) h.kbig

theorem Bounds.kpos (h : Bounds s k d M) : 0 < k :=
  zero_lt_one.trans_le h.kone

theorem Bounds.kM (h : Bounds s k d M) : k ≤ M :=
  (le_self_pow₀ h.kone (by decide : (1000:ℕ) ≠ 0)).trans h.mb

theorem Bounds.Mbig (h : Bounds s k d M) : 1000 ≤ M := h.kbig.trans h.kM
theorem Bounds.Mone (h : Bounds s k d M) : 1 ≤ M := h.kone.trans h.kM
theorem Bounds.Mpos (h : Bounds s k d M) : 0 < M := h.kpos.trans_le h.kM

theorem inv_powers {x : ℝ} (xp : 1 ≤ x) {m n : ℕ} (le : m ≤ n) : 1/x^n ≤ 1/x^m :=
  one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le xp) m) (pow_le_pow_right₀ xp le)

theorem Bounds.collapse (h : Bounds s k d M) : 1/k^120 ≤ 1/k^81 :=
  inv_powers h.kone (by decide : (81:ℕ) ≤ 120)

theorem Bounds.qpos (h : Bounds s k d M) (reg : Regular a k d) : 0 < a.q := by
  have := h.kpos
  have := h.dpos
  exact lt_of_lt_of_le (by positivity) reg.min

theorem Bounds.discard (h : Bounds s k d M) (reg : Regular a k d) :
    s.p.pr (fun i => i ∉ s.H ∧ i ∉ s.core a) ≤ 2/k^50 := by
  classical
  have kd := h.dpos
  let E := univ.filter (fun i => i ∉ s.H ∧ i ∉ s.core a)
  have each (i : I) (hi : i ∈ E) : s.p.mass i ≤ a.q := by
    obtain ⟨lo,no⟩ := (mem_filter.mp hi).2
    by_contra! hg
    apply no
    apply s.maximal (D := {i}) _ (mem_singleton_self i)
    intro j hj
    obtain rfl := mem_singleton.mp hj
    refine ⟨lo,hg.le.trans (s.p.mass_le_pr ?_)⟩
    exact ⟨mem_singleton_self _,(s.refl _).le.trans reg.rn⟩
  calc
    _ = ∑ i ∈ E, s.p.mass i := s.p.pr_eq_sum _
    _ ≤ E.card * a.q := (sum_le_card_nsmul _ _ _ each).trans_eq (nsmul_eq_mul _ _)
    _ ≤ d * (2/k^50/d) := mul_le_mul
      ((Nat.cast_le.mpr (card_le_univ _)).trans h.size) reg.max (h.qpos reg).le kd.le
    _ = _ := mul_div_cancel₀ _ kd.ne'

private theorem reach (h : Bounds s k d M) :
    ∃ N : ℕ, (N:ℝ) * (10/k^200) ≤ 1/k^120 ∧ 8*k^4/d < N*(1/(2*k^50*d)) := by
  have kp := h.kpos
  have dp := h.dpos
  let N := ⌈32*k^54⌉₊
  have nlo : 32*k^54 ≤ N := Nat.le_ceil _
  have nhi : (N:ℝ) ≤ 33*k^54 := by
    have h' : (N:ℝ) < 32*k^54+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h',one_le_pow₀ (n := 54) h.kone]
  refine ⟨N,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right nhi (by positivity : 0 ≤ 10/k^200)).trans ?_
    have p : 330 ≤ k^26 := le_trans (by linarith only [h.kbig]) (le_self_pow₀ h.kone (by decide))
    field_simp
    linarith only [p]
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right nlo (by positivity))
    field_simp
    norm_num

private theorem crossing (hi : i ∈ s.core a) (l : s.Link a i j)
    {t : ℝ} (pos : 0 < t) (large : t ≤ s.ρ i j) :
    ∃ y ∈ s.core a, t ≤ s.ρ i y ∧ s.ρ i y ≤ t + a.ξ := by
  by_contra none
  apply not_lt.mpr large
  refine (l (fun x => x ∈ s.core a ∧ s.ρ i x < t) ?_ ⟨hi,(s.refl i).trans_lt pos⟩).2
  intro x _ y hy e fx
  refine ⟨hy,lt_of_not_ge fun yl => none ⟨y,hy,yl,?_⟩⟩
  exact (s.tri i x y).trans (add_le_add fx.2.le e)

private theorem radial (reg : Regular a k d) {δ : ℝ} (w : 0 < δ) (sm : a.ξ ≤ 2*δ)
    (hi : i ∈ s.core a)
    (l : s.Link a i j) (n : ℕ) (near : (n:ℝ) * (10*δ) ≤ s.ρ i j) :
    n*(1/(2*k^50*d)) ≤ s.p.pr (fun x => s.ρ i x ≤ n*(10*δ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact s.p.pr_nonneg _
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at near ⊢
    let r := (n:ℝ)*(10*δ)
    have rp : 0 ≤ r := by unfold r; positivity
    obtain ⟨y,hy,yl,yu⟩ := crossing hi l (add_pos_of_nonneg_of_pos rp (show 0 < 3*δ by positivity))
      (by dsimp [r]; linarith only [near,w])
    let E := fun x => s.ρ i x ≤ r
    let F := fun x => x ∈ s.core a ∧ s.ρ y x ≤ a.r
    have dis (x : I) (e : E x) (f : F x) : False := by
      have tri := s.tri i x y
      rw [s.symm x y] at tri
      change s.ρ i x ≤ r at e
      linarith only [e,tri,f.2,yl,reg.edge,sm,w]
    have old : n*(1/(2*k^50*d)) ≤ s.p.pr E := ih (by linarith only [near,w])
    have new : 1/(2*k^50*d) ≤ s.p.pr F := reg.min.trans (s.dense a y hy).2
    refine (add_le_add old new).trans ?_
    rw [← s.p.pr_or_of_disjoint dis]
    apply s.p.pr_mono
    intro x hx
    rcases hx with e | f
    · change s.ρ i x ≤ r at e
      change s.ρ i x ≤ ((n:ℝ)+1)*(10*δ)
      dsimp [r] at e
      linarith only [e,w]
    · dsimp [r] at yu
      linarith only [yu,f.2,reg.edge,sm,w,s.tri i y x]

set_option maxRecDepth 4096 in
theorem Bounds.diameter (h : Bounds s k d M) (reg : Regular a k d) (hi : i ∈ s.core a)
    (l : s.Link a i j) : s.ρ i j ≤ 1/k^120 := by
  by_contra! far
  obtain ⟨N,step,excess⟩ := reach h
  apply excess.not_ge
  have kp := h.kpos
  have rad : 0 < 1/k^200 := by positivity
  rw [show 10/k^200 = 10*(1/k^200) by ring] at step
  refine (radial reg rad (by rw [← mul_div_assoc,mul_one]; exact reg.small)
    hi l N (step.trans far.le)).trans ?_
  apply le_trans _ (h.low _ (s.dense a i hi).1)
  exact s.p.pr_mono fun _ e => e.trans (step.trans h.collapse)

theorem Bounds.upper (h : Bounds s k d M) (reg : Regular a k d) (i : I) :
    s.p.pr (fun j => j ∈ s.core a ∧ s.label a j = i) ≤ 8*k^4/d := by
  by_cases hi : i ∈ s.core a
  · apply le_trans _ (h.low _ (s.dense a i hi).1)
    apply s.p.pr_mono
    intro j hj
    have l := s.label_link a j
    rw [hj.2] at l
    exact (h.diameter reg hi (s.flip l)).trans h.collapse
  · have z : s.p.pr (fun j => j ∈ s.core a ∧ s.label a j = i) = 0 := by
      apply s.p.pr_eq_zero
      intro j hj
      exact hi (hj.2 ▸ s.inside (s.label_link a j) hj.1)
    rw [z]
    have := h.dpos
    positivity

theorem Bounds.lower (reg : Regular a k d) (hi : i ∈ s.core a) :
    1/(2*k^50*d) ≤ s.p.pr (fun j => j ∈ s.core a ∧ s.label a j = s.label a i) := by
  apply (reg.min.trans (s.dense a i hi).2).trans
  exact s.p.pr_mono fun j hj => ⟨hj.1,(s.label_eq.mpr (s.edge hi hj.1 (hj.2.trans reg.edge))).symm⟩

end BabaiDiameter.LogLog.Packing.Light
