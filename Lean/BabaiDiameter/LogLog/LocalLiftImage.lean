import BabaiDiameter.Lifts.Invisible

/-! Short representatives for generators of derived subgroups in an image.
The cost of conjugation is estimated in the target. Each representative
remains in the corresponding derived subgroup of the source. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.LocalLift
open Real Subgroup Layers Vtlean.NonVN
open scoped commutatorElement
variable {H L : Type*} [Group H] [Group L] {V : BallSystem H} {f : H →* L}
  {D : Subgroup H} {s t X : ℝ} {A : Finset L}

theorem lift_word (a : ∀ x ∈ A, ∃ y ∈ V.sets 1, f y = x)
    (ht : 0 ≤ t) {z : L} (hz : z ∈ ball A t) : ∃ y ∈ V.sets t, f y = z := by
  obtain ⟨w,hw,len,rfl⟩ := (mem_ball_iff ht).mp hz
  suffices ∃ y ∈ V.sets w.length, f y = w.prod by
    obtain ⟨y,hy,eq⟩ := this
    exact ⟨y,V.mono len hy,eq⟩
  clear len hz
  induction w with
  | nil => exact ⟨1,V.one (by positivity),map_one _⟩
  | cons x w ih =>
    rw [List.forall_mem_cons] at hw
    obtain ⟨y,hy,eq⟩ := ih hw.2
    have letter : ∃ v ∈ V.sets 1, f v = x := by
      rcases hw.1 with h | h
      · exact a _ h
      obtain ⟨v,hv,e⟩ := a _ h
      exact ⟨v⁻¹,V.inv hv,by rw [map_inv,e,inv_inv]⟩
    obtain ⟨v,hv,ev⟩ := letter
    rw [List.length_cons,Nat.cast_succ,add_comm,List.prod_cons]
    exact ⟨v*y,V.mul zero_le_one (by positivity) hv hy, by rw [map_mul,ev,eq]⟩

def reps (V : BallSystem H) (f : H →* L) (D : Subgroup H) (s : ℝ) : Set L :=
  {z | ∃ y ∈ V.sets s, y ∈ D ∧ f y = z}

def Tracks (V : BallSystem H) (f : H →* L) (D : Subgroup H) (s : ℝ) : Prop :=
  Subgroup.closure (reps V f D s) = D.map f

theorem reps_le : Subgroup.closure (reps V f D s) ≤ D.map f := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,_,hx,rfl⟩
  exact ⟨x,hx,rfl⟩

theorem Tracks.mono (h : Tracks V f D s) (le : s ≤ t) : Tracks V f D t := by
  apply le_antisymm reps_le
  refine h.ge.trans (Subgroup.closure_mono ?_)
  rintro _ ⟨x,hx,dx,rfl⟩
  exact ⟨x,V.mono le hx,dx,rfl⟩

theorem start (f : H →* L) (h : Controlled V s D) : Tracks V f D s := by
  obtain ⟨S,eq,hs⟩ := h
  apply le_antisymm reps_le
  have e : D.map f = Subgroup.closure (f '' S) := by rw [← eq,MonoidHom.map_closure]
  refine e.le.trans (Subgroup.closure_mono ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hs hx,eq ▸ Subgroup.subset_closure hx,rfl⟩

theorem Tracks.next [Finite L] [D.Normal] (h : Tracks V f D s)
    (hs : 0 ≤ s) (onto : Function.Surjective f)
    (gen : Subgroup.closure (A : Set L) = ⊤)
    (a : ∀ x ∈ A, ∃ y ∈ V.sets 1, f y = x) (size : log (Nat.card L) ≤ X) :
    Tracks V f ⁅D,D⁆ (overhead 1 X + 4*s) := by
  have : (D.map f).Normal := (inferInstance : D.Normal).map _ onto
  apply le_antisymm reps_le
  rw [Subgroup.map_commutator,← Layers.normal_pairs (show Subgroup.closure (reps V f D s) =
    D.map f from h),← short_normal_generation gen _ size]
  apply Subgroup.closure_mono
  rintro _ ⟨g,hg,_,⟨_,⟨x,hx,dx,rfl⟩,_,⟨y,hy,dy,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨u,hu,rfl⟩ := lift_word a (Nat.cast_nonneg _) hg
  refine ⟨u * ⁅x,y⁆ * u⁻¹,?_,?_,?_⟩
  · have le : 2*((⌈2*X⌉₊:ℝ))+(2*s+2*s) ≤ overhead 1 X + 4*s := by
      unfold overhead
      linarith
    exact V.mono le (V.conjugate (by positivity) (by positivity) hu (V.commutator hs hs hx hy))
  · exact Subgroup.Normal.conj_mem _ (commutator_mem_commutator dx dy) _
  · rw [map_mul,map_mul,map_inv,map_commutatorElement]

theorem Tracks.derived [Finite L] [D.Normal] (h : Tracks V f D s)
    (hs : 0 ≤ s) (onto : Function.Surjective f)
    (gen : Subgroup.closure (A : Set L) = ⊤)
    (a : ∀ x ∈ A, ∃ y ∈ V.sets 1, f y = x) (size : log (Nat.card L) ≤ X)
    (k : ℕ) : Tracks V f (Layers.term D k) (4^k * (s + overhead 1 X)) := by
  have nn := overhead_nn (X:=X) (show (0:ℝ) ≤ 1 from zero_le_one)
  have run (i : ℕ) : Tracks V f (Layers.term D i)
      (4^i*s + overhead 1 X/3*(4^i-1)) := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      have p := sub_nonneg.mpr (one_le_pow₀ (n:=i) (by norm_num : (1:ℝ) ≤ 4))
      rw [Layers.succ,pow_succ]
      exact (ih.next (by positivity) onto gen a size).mono (by apply le_of_eq; ring)
  exact (run k).mono (by
    linarith only [nn,mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) k) nn])

end BabaiDiameter.LogLog.LocalLift
