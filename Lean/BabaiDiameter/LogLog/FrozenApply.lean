import BabaiDiameter.LogLog.FrozenApplyChart

/-! A common conjugation record for a nontrivial soluble subset in a frame. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Vtlean.NonVN Freezing
open scoped Classical

theorem freezing {s : Scales} (large : 10^600 ≤ s.q) (f : Frame s)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A : f.Q → Matrix I I ℂ)
    (dim : Real.log (2*(Fintype.card I:ℝ)) ≤ 10^250*s.W)
    (m : LocalModel (f.V.sets ((s.P:ℝ)^100000)) (1/(s.P:ℝ)^10000) A)
    (gap : Gap (f.V.sets ((s.P:ℝ)^100000)) (1/2) A)
    (T : Finset f.Q) (short : T ⊆ f.V.sets (s.short*s.W^3))
    (sol : Group.IsSolvable (Subgroup.closure (T:Set f.Q))) (nt : ∃ x ∈ T, x ≠ 1) :
    ∃ z ∈ ball T (Real.sqrt (s.P:ℝ)), z ≠ 1 ∧ z ∈ f.V.sets ((s.P:ℝ)^6) ∧
      Real.log ((T.image (fun g => g*z*g⁻¹)).card:ℝ) ≤ 10^530*s.W^3 := by
  let H := Subgroup.closure (T : Set f.Q)
  have eq : H = Subgroup.closure (T : Set f.Q) := rfl
  have nontriv := Freezing.live nt eq
  obtain ⟨S,a⟩ := Freezing.alphabet T eq
  obtain ⟨R,Z,b⟩ := Freezing.budget large
  obtain ⟨chart,frob⟩ := b.chart a short dim m gap
  have size : Real.log (Nat.card H) ≤ s.a.Y :=
    (Frozen.log_le H.card_le_card_group).trans (f.volume.trans s.XY)
  have one : (1:ℝ) ≤ Z := by
    exact_mod_cast ((by decide : 1 ≤ 10^10).trans b.large)
  have term : Subgroup.derivedSeries H (Length.total s.a.Y) = ⊥ := Length.end_at size
  obtain ⟨z,word,ne,count⟩ := Frozen.common_orbit S a.adm Z R b.large b.lo b.slow
    (size.trans b.volume) (fun x => A x.val) chart (b.dim Fintype.card_pos dim) frob
    (Length.total s.a.Y) b.rounds (b.depth.trans (le_self_pow₀ one (by decide))) term
  have hcount := count.trans b.count
  have hnum := (a.count (dec:=Classical.typeDecidableEq H) nt z).trans hcount
  exact ⟨z.val,ball_mono b.short (a.project _ (by positivity) z word),
    fun h => ne (Subtype.ext h),b.project_cost a short (r:=(Z:ℝ)^277) (by positivity)
      (pow_le_pow_right₀ one (by decide)) word,
    hnum⟩

end BabaiDiameter.LogLog
