import BabaiDiameter.LogLog.Descent

/-! Uncharged transitions and the record kept at a charged one. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Matrix
open scoped Classical
variable {s : Scales}

theorem Scales.R1 (s : Scales) : 1 ≤ (s.R:ℝ) :=
  (log_nonneg_iff s.Rp).mp (zero_le_one.trans s.J1)

theorem Scales.RU (s : Scales) : (s.R:ℝ) ≤ s.U :=
  (le_self_pow₀ s.R1 (by decide : (1201:ℕ) ≠ 0)).trans s.U_covers

def Exclusion (s : Scales) : Prop := ∀ f : Frame s, ¬ ∀ z, z ∈ f.V.sets s.short

namespace Stage
variable {cut : Cutoff s.a.A s.P} {M : ℝ} {x y : Stage s}

def Free (cut : Cutoff s.a.A s.P) (M : ℝ) (x : Stage s) : Prop :=
  ∃ y : Stage s, y.f.Below x.f ∧ y.δ cut ≤ x.δ cut + x.r*s.U ∧
    s.Action M (x.read cut) (y.read cut) 0

def charge (x y : Stage s) := 1 + max (log x.b - log y.b) 0

structure Move (cut : Cutoff s.a.A s.P) (M : ℝ) (x y : Stage s) (c : ℝ) : Prop where
  below : y.f.Below x.f
  drift : y.δ cut ≤ x.δ cut + x.r*s.U
  act : s.Action M (x.read cut) (y.read cut) c

theorem Move.width {c : ℝ} (h : Move cut M x y c) : (y.read cut).w ≤ (x.read cut).w :=
  max_le_max (Nat.cast_le.mpr h.below.width) le_rfl

def replace (x : Stage s) {t : ℝ} (tp : 0 < t) {A : Finset x.f.Q} (a : Admissible A)
    (sub : A ⊆ x.balls.sets t) : Stage s where
  f := x.f
  p := x.p
  r := x.r*t
  rp := mul_pos x.rp tp
  A := A
  good := a
  move := fun _ h => x.mem.mp (sub h)

theorem stay (x : Stage s) (cut : Cutoff s.a.A s.P) : x.δ cut ≤ x.δ cut + x.r*s.U :=
  le_add_of_nonneg_right (mul_nonneg x.rp.le s.Up.le)

theorem enlarge (ready : x.Ready cut) (ex : Exclusion s) (small : x.b < s.J) :
    x.Free cut M := by
  have miss : ¬ ∀ z, z ∈ x.balls.sets s.R :=
    fun h => ex x.f fun z => x.short cut ready s.RU (h z)
  obtain ⟨a,sub,le⟩ := table_enlarge _ x.good s.R1 x.unit miss
  exact ⟨x.replace s.Rp a sub,Frame.Below.refl _,x.stay cut,.enlarge small le le_rfl⟩

theorem jump (big : s.J ≤ x.b) {t : ℝ} (tp : 0 < t) (hi : t ≤ (s.R:ℝ)^1201)
    {A : Finset x.f.Q} (a : Admissible A) (sub : A ⊆ x.balls.sets t)
    (gain : 1.001*x.b ≤ log (A.card:ℝ)) : x.Free cut M :=
  ⟨x.replace tp a sub,Frame.Below.refl _,x.stay cut,
   .jump big (mul_le_mul_of_nonneg_left hi x.rp.le) gain⟩

theorem grow (big : s.J ≤ x.b) {t : ℝ} (lo : (s.R:ℝ) ≤ t)
    {A : Finset x.f.Q} (a : Admissible A) (sub : A ⊆ x.balls.sets t)
    (gain : x.b*t^(1/s.ℓ) ≤ log (A.card:ℝ)) : x.Free cut M := by
  refine ⟨x.replace (s.Rp.trans_le lo) a sub,Frame.Below.refl _,x.stay cut,
    .grow big (mul_le_mul_of_nonneg_left lo x.rp.le) ?_⟩
  change x.b*(x.r*t/x.r)^(1/s.ℓ) ≤ log (A.card:ℝ)
  rwa [mul_div_cancel_left₀ _ x.rp.ne']

end Stage
end BabaiDiameter.LogLog
