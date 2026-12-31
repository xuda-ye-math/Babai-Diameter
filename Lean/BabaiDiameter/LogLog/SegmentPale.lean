import BabaiDiameter.LogLog.SegmentPaleOrbit

/-! A common admissible displacement state on the larger test ball. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real
open scoped ComplexOrder MatrixOrder commutatorElement Classical

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

set_option maxRecDepth 8192 in
theorem weak_state (a : Segment x) (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
    (deny : ¬ r.Resolves w cut x) :
    ∃ ρ : Matrix a.I a.I ℂ, Quantum.State ρ ∧ ν x*ρ.opNorm ≤ 1 ∧
      ∀ z ∈ x.balls.sets ((s.R:ℝ)^(0.1:ℝ)), z ≠ 1 →
        2/s.W^2 ≤ ((a.M z-1)*CFC.sqrt ρ).frobeniusNorm := by
  let X := {z : x.f.Q // z ∈ x.balls.sets ((s.R:ℝ)^(0.1:ℝ)) ∧ z ≠ 1}
  have sub := x.balls.mono (Real.rpow_le_self_of_one_le s.R1 (by norm_num : (0.1:ℝ) ≤ 1))
  have unit (z : x.f.Q) (hz : z ∈ x.balls.sets ((s.R:ℝ)^(0.1:ℝ))) :=
    a.localModel.unitary z (sub hz)
  obtain ⟨ρ,h,op,ok⟩|⟨μ,Z,ps,t,small⟩ := Pale.tests (v := ν x) (L := s.W) (fun i : X => a.M i.val)
    (fun i => unit _ i.property.1) s.Wp a.vp a.enough
  · exact ⟨ρ,h,op,fun z hz nz => ok ⟨z,hz,nz⟩⟩
  obtain ⟨n,len,decay⟩ := Pale.depth s
  have into := x.balls.mono (Pale.reach len)
  have ep : 0 ≤ 10*Real.sqrt x.base/(s.R:ℝ)^250 :=
    div_nonneg (by positivity) (pow_nonneg s.Rp.le _)
  obtain ⟨y,hy,ny,d⟩ := weak_word x.balls a.U a.uni a.W a.iso (Real.rpow_nonneg s.Rp.le _)
    ep a.M unit (fun z hz => a.near z (sub hz)) μ (fun i => i.val) (fun i => i.property)
    (by linarith only [s.W_large] : 10 ≤ s.W) (Pale.count_size w)
    (Nat.one_le_cast.mpr s.count_pos) n
    (fun _ hy ny => Pale.pass w r st deny μ (fun i => i.val) (fun i => i.property)
      (into hy) ny) Z ps small
  have l := a.sep y (into hy) ny 1 norm_one
  rw [one_smul] at l
  exact False.elim ((not_lt_of_ge (d.trans (Pale.comparison a w len decay t))) l)

end BabaiDiameter.LogLog.Bridge.Segment
