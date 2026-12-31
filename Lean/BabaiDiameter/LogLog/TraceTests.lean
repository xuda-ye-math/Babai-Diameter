import BabaiDiameter.Motion.Simultaneous
import BabaiDiameter.Models.Separation

/-! Domain and error margins needed by one contraction. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Trace
open Motion
open scoped commutatorElement
open Matrix Real
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Ω : Finset G} {M : G → Matrix I I ℂ} {ε t s : ℝ} {n : ℕ} {V : BallSystem G}

def LocalTests (V : BallSystem G) (n : ℕ) (t : ℝ) (Ω : Finset G) : Prop :=
  ∀ (x : Fin n → G), (∀ i, x i ∈ Ω) → (∀ i, x i ≠ 1) → ∀ z ∈ Ω, z ≠ 1 →
    ∃ l ∈ V.sets t, ∃ E : Finset (Fin n), (n:ℝ)/10^40 ≤ E.card ∧
      ∀ i ∈ E, ⁅x i,l*z*l⁻¹⁆ ≠ 1

theorem LocalTests.mono {r : ℝ} (sim : LocalTests V n t Ω) (le : t ≤ r) :
    LocalTests V n r Ω := by
  intro x hx nx z hz nz
  obtain ⟨l,hl,rest⟩ := sim x hx nx z hz nz
  exact ⟨l,V.mono le hl,rest⟩

theorem LocalTests.single (sim : LocalTests V n t Ω) (np : (0:ℝ) < n)
    {x y : G} (hx : x ∈ Ω) (nx : x ≠ 1) (hy : y ∈ Ω) (ny : y ≠ 1) :
    ∃ l ∈ V.sets t, ⁅x,l*y*l⁻¹⁆ ≠ 1 := by
  obtain ⟨l,hl,E,many,good⟩ := sim (fun _ => x) (fun _ => hx) (fun _ => nx) y hy ny
  have pos : 0 < (E.card:ℝ) := lt_of_lt_of_le (by positivity) many
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.cast_pos.mp pos)
  exact ⟨l,hl,good i hi⟩

structure Budget (V : BallSystem G) (n : ℕ) (t : ℝ) (Ω : Finset G)
    (ε : ℝ) (M : G → Matrix I I ℂ) : Prop where
  large : (10:ℝ)^104 ≤ n
  pos : 0 ≤ t
  domain : V.sets (100*n^2*t) ⊆ Ω
  model : LocalModel Ω ε M
  sep : Separated Ω (1/20000) M
  fine : ε ≤ 1/10^51
  precise : 100*n^2*ε*√(Fintype.card I) ≤ 1/10^9
  sim : LocalTests V n t Ω

namespace Budget
variable (b : Budget V n t Ω ε M)
include b

theorem np : (0:ℝ) < n := lt_of_lt_of_le (by norm_num) b.large

theorem strong : 2 ≤ (n:ℝ)^2 := by nlinarith only [b.large]

theorem lower : 12*t ≤ 4*n^2*t :=
  mul_le_mul_of_nonneg_right (by nlinarith only [b.large]) b.pos

theorem room : V.sets (4*n^2*t) ⊆ Ω :=
  (V.mono (by gcongr <;> first | exact b.pos | norm_num : 4*(n:ℝ)^2*t ≤ 100*n^2*t)).trans b.domain

theorem twelve : V.sets (12*t) ⊆ Ω := (V.mono b.lower).trans b.room

theorem sub : V.sets t ⊆ Ω := (V.mono (by linarith only [b.pos] : t ≤ 12*t)).trans b.twelve

theorem floor {w : G} (hw : w ∈ V.sets t) (nw : w ≠ 1) :
    1/20000 ≤ (M w-1).frobeniusNorm := by
  have le := b.sep _ (b.sub hw) nw 1 norm_one
  rw [one_smul] at le
  exact le.trans (opNorm_le_frobeniusNorm _)

theorem margin (lo : 1/20000 ≤ s) :
    (11*ε+4*(4*n^2*ε))*√(Fintype.card I) ≤ s/4 := by
  have a := mul_le_mul_of_nonneg_right b.strong
    (mul_nonneg b.model.nonneg (sqrt_nonneg (Fintype.card I)))
  linarith only [a,b.precise,lo]

theorem first (lo : 1/20000 ≤ s) :
    3*ε*√(Fintype.card I) ≤ s := by
  have a := mul_le_mul_of_nonneg_right b.strong
    (mul_nonneg b.model.nonneg (sqrt_nonneg (Fintype.card I)))
  linarith only [a,b.precise,lo]

end Budget
end BabaiDiameter.LogLog.Trace
