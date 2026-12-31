import BabaiDiameter.LogLog.ExcludeData
import BabaiDiameter.LogLog.ExcludeExpansion

/-! Pair each short generator with its permutation of the blocks.
The second image is small by the movement test. Short generators of
the residual of the pairs therefore project to block-fixing elements. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Exclude
open Real Subgroup Layers Blocks
open Vtlean.NonVN

variable {s : Scales} {e : Estimates} {G I J : Type} [Group G] [Finite G]
  [Fintype I] [DecidableEq I] [Fintype J] {V : BallSystem G} {M : G → Matrix I I ℂ}
  {S : Finset G} {D : Subgroup G} {t Y : ℝ} {a : I → J}
  {σ : G → Equiv.Perm J} {χ : J → G → ℂˣ}

theorem local_pair (h : Blocks.Action V t Y D M a σ) (sub : S ⊆ V.sets t)
    (le : (s.P:ℝ) ≤ Y^40) {z : Lifts.graph S σ}
    (hz : z ∈ (wordBalls (Lifts.letters S σ)).sets s.P) :
    Within V t Y 90 (Lifts.first S σ z) ∧ σ (Lifts.first S σ z) = Lifts.second S σ z := by
  have m := ball_mono le hz
  refine ⟨?_,(h.exactOn sub).check m⟩
  have pos := pow_nonneg h.toChart.Ypos.le 40
  have w := V.words h.start pos sub (Lifts.projects pos m)
  rw [mul_comm] at w
  exact h.toChart.mono (m:=40) w (by decide)

variable [DecidableEq J]

theorem pairs (h : Columns.Setting V t Y D M a σ χ) (S : Finset G)
    (vol : log (Nat.card G) ≤ s.a.Y) (dim : log (2*Fintype.card I) ≤ s.q^2*s.W) :
    ∃ A : ℝ, (s.a.Y:ℝ) ≤ A ∧ log A ≤ s.q^2*s.W ∧
      Generating (wordBalls (Lifts.letters S σ)) (Lifts.letters S σ) 1 (A^11) := by
  let A := max (s.a.Y:ℝ) (2*Fintype.card I)
  have lo : (s.a.Y:ℝ) ≤ A := le_max_left ..
  have : Nonempty J := h.chart.model.dimension.map a
  have card : (Fintype.card J:ℝ) ≤ A := by
    apply (Nat.cast_le.mpr (Detection.card h)).trans
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
      (le_max_right ..)
  refine ⟨A,lo,?_,Lifts.generated S σ ((high s).1.trans lo) (vol.trans lo)
    (Detection.permutations (by linarith only [s.Y2,lo]) card)⟩
  unfold A
  rcases max_choice (s.a.Y:ℝ) (2*Fintype.card I) with eq|eq
  · rw [eq,s.logY]
    exact (mul_le_of_le_one_right s.Wp.le (by linarith only [log_two_lt_d9])).trans
      (le_mul_of_one_le_left s.Wp.le (one_le_pow₀ s.q1))
  · rwa [eq]

theorem small_image (r : Ready e s) (h : Columns.Setting V t Y D M a σ χ)
    (gap : Detection.Lower V t Y M (Fintype.card I))
    (dim : log (2*Fintype.card I) ≤ s.q^2*s.W) (sub : S ⊆ V.sets t)
    (le : (s.P:ℝ) ≤ Y^40) {X : ℝ}
    (gen : Generating (wordBalls (Lifts.letters S σ)) (Lifts.letters S σ) 1 X) :
    Small s.B (⊤ : Subgroup (Lifts.second S σ).range) := by
  have : Nonempty I := h.chart.model.dimension
  let q := Lifts.second S σ
  let U := InnerKernel.image (wordBalls (Lifts.letters S σ)) q.rangeRestrict
  obtain ⟨p,inj,label⟩ := expand h.onto (dimensions h.toSystem.toAction sub)
  apply r.move p inj dim U _ (Finset.Subset.refl _)
    (InnerKernel.image_gen gen q.rangeRestrict_surjective)
  intro x hx ne
  obtain ⟨z,hz,rfl⟩ := InnerKernel.mem_image.mp hx
  obtain ⟨short,eval⟩ := local_pair h.toSystem.toAction sub le hz
  have nt : σ (Lifts.first S σ z) ≠ 1 := fun eq => ne (Subtype.ext (eval.symm.trans eq))
  have moved := Detection.moved gap h short nt
  rw [eval] at moved
  exact moved.trans (mul_le_mul_of_nonneg_left (moved_points label (q.rangeRestrict z))
    (by norm_num))

theorem fixing (r : Ready e s) (h : Columns.Setting V t Y D M a σ χ)
    (gap : Detection.Lower V t Y M (Fintype.card I))
    (vol : log (Nat.card G) ≤ s.a.Y) (dim : log (2*Fintype.card I) ≤ s.q^2*s.W)
    (sub : S ⊆ V.sets t) (gen : Subgroup.closure (S:Set G) = ⊤)
    (le : (s.P:ℝ) ≤ Y^40) :
    ∃ A : Set G, Subgroup.closure A = residual s.B ⊤ ∧
      ∀ x ∈ A, Within V t Y 90 x ∧ σ x = 1 := by
  let f := Lifts.first S σ
  let q := Lifts.second S σ
  have sur : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← gen]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨z,_,eq,_⟩ := Lifts.lift S σ hx
    exact ⟨z,eq⟩
  obtain ⟨A,lo,size,gg⟩ := pairs h S vol dim
  have sm := small_image r h gap dim sub le gg
  have subker := (small_iff_ker ⊤ q.rangeRestrict).mp (sm.subgroup le_top)
  obtain ⟨B,eq,short⟩ := r.control lo size gg
  refine ⟨f '' B,by rw [← MonoidHom.map_closure,eq,residual_image s.B f sur],?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨a,b⟩ := local_pair h.toSystem.toAction sub le (short hz)
  have d : q.rangeRestrict z = 1 :=
    MonoidHom.mem_ker.mp (subker (eq.le (Subgroup.subset_closure hz)))
  exact ⟨a,b.trans (congrArg Subtype.val d)⟩

end BabaiDiameter.LogLog.Exclude
