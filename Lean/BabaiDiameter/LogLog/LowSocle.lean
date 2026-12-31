import BabaiDiameter.LogLog.LowShrink

/-! The lifting radius is the original alphabet radius times a single
factor L. The depth bound is available at any larger chart radius. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

variable {w : World s} {r : Rates s} {M : ℝ}

theorem largest {ι : Type} [Finite ι] (f : ι → ℝ) (P : ι → Prop) :
    ∃ a : ℝ, 0 ≤ a ∧ (∀ i, P i → f i ≤ a) ∧
      ∀ b : ℝ, 0 ≤ b → (∀ i, P i → f i ≤ b) → a ≤ b := by
  let : Fintype ι := Fintype.ofFinite _
  let S := insert 0 ((Finset.univ.filter P).image f)
  have sn : S.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  refine ⟨S.max' sn,Finset.le_max' _ _ (Finset.mem_insert_self ..),
    fun i h => Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))),?_⟩
  intro b bn B
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|h
  · exact bn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact B i (Finset.mem_filter.mp hi).2

variable {J : Subgroup x.f.Q} [Fintype J] {F : Type} [Group F] [Finite F] {a : ℝ}

omit [Finite F] in
theorem Span.stop (u : Span s t) (h : Low x) (φ : J →* F) [Group.IsSolvable φ.ker]
    (S : Finset J) (ctl : Controlled ((wordBalls x.A).restrict J) (3*reach t)
      (closure (S:Set J) ⊓ φ.ker)) :
    term (closure (S:Set J) ⊓ φ.ker) (depth t) = ⊥ := by
  have : Group.IsSolvable (closure (S:Set J) ⊓ φ.ker : Subgroup J) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective inf_le_right)
  exact u.inside_depth h J ctl

set_option maxHeartbeats 600000 in
theorem Span.factor (u : Span s t) (h : Low x) (w : World s) (φ : J →* F)
    [Group.IsSolvable φ.ker] (S : Finset J)
    (sub : S ⊆ ((wordBalls x.A).restrict J).sets (reach t))
    (short : ∀ y ∈ Socle.soc F, ∃ x ∈ S, φ x = y)
    (ctl : Controlled ((wordBalls x.A).restrict J) (3*reach t)
      (closure (S:Set J) ⊓ φ.ker))
    {ι : Type} [Finite ι] {T : ι → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (d : (∀ i, T i) ≃* Socle.soc F) (i : ι) (other : ¬ IsAlternatingCopy (T i)) :
    log (Nat.card (T i)) ≤ 10^8*w.e.C*(budget s t)^2 := by
  obtain ⟨z⟩ := h.compression w u
  have m := u.chart h z
  have v := LocalVisible.restrict_volume (H:=J) (V:=wordBalls x.A) (t:=reach t*Y t^50) (m.nn 50) le_rfl (u.chart_volume h)
  have f := local_simple w.e (m.restrict J) v φ S sub short (u.stop h φ S ctl)
    u.cost na d i other
  rw [Fintype.card_fin] at f
  apply f.trans
  have a : 1 ≤ (z.d:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp z.dp)
  have b := zero_le_one.trans w.e.large
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg (by linarith only [a]))
    (z.logarithm h u) 2) (by positivity)

set_option maxHeartbeats 650000 in
theorem Funds.socle (p : Funds w r) (h : Low x) (ap : 0 < a) (fit : a ≤ s.R)
    (gen : Controlled (wordBalls x.A) a J) (φ : J →* F) [Group.IsSolvable φ.ker]
    (red : Socle.Reduced F) (onto : Function.Surjective φ)
    (size : log (Nat.card F) ≤ volume s) :
    ∃ S : Finset J, S ⊆ ((wordBalls x.A).restrict J).sets (a*L s.J) ∧
      (∀ y ∈ Socle.soc F, ∃ x ∈ S, φ x = y) ∧
      Controlled ((wordBalls x.A).restrict J) (3*(a*L s.J)) (closure (S:Set J) ⊓ φ.ker) := by
  obtain ⟨ι,f,T,g,ft,st,na,⟨d⟩⟩ := red.split
  obtain ⟨M,pos,bnd,least⟩ := largest (fun i => log (Nat.card (T i)))
    (fun i => ¬ IsAlternatingCopy (T i))
  have top : log (Nat.card (∀ i, T i)) ≤ volume s := by
    rw [Nat.card_congr d.toEquiv]
    exact Retention.restrict_size _ size
  have upper := least _ (by linarith only [vbig (s:=s)] : 0 ≤ volume s)
    (fun i _ => Socle.each_size top i)
  have u := p.span pos upper
  let V := (wordBalls x.A).restrict J
  obtain ⟨S,sub,_,short,ctl⟩ := (wide_lift w.e).choose_spec na d red φ onto V (V.sets a)
    a (volume s) M ap.le (Finset.Subset.refl _) (Sections.generate gen ap.le).gen vbig size pos bnd

  have le := (p.start pos ap fit).trans u.reach_lower
  have z := zero_le_one.trans w.e.large
  have improved := least _ (by positivity : 0 ≤ 10^8*w.e.C*(budget s (width s M))^2)
    (u.factor h w φ S (sub.trans (V.mono le)) short
      (ctl.mono (mul_le_mul_of_nonneg_left le (by norm_num))) na d)
  have narrow := p.shrink u pos improved ap
  exact ⟨S,sub.trans (V.mono narrow),short,
    ctl.mono (mul_le_mul_of_nonneg_left narrow (by norm_num))⟩

end Low
end BabaiDiameter.LogLog
