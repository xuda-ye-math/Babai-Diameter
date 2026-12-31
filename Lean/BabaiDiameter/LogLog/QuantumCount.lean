import BabaiDiameter.LogLog.QuantumCountLabel
import BabaiDiameter.LogLog.CommonSum

/-! Controlled deep subgroups that commute in the prescribed order
consume disjoint increments of a single entropy budget. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open scoped Classical

theorem commuting_count {s : Scales} (large : 10^600 ≤ s.q) (d : Mother s)
    {n : ℕ} (nl : (n:ℝ) ≤ s.P) (L : Fin n → Subgroup s.a.G)
    (setup : ∀ i, L i ≠ ⊥ ∧ Deep s.B (L i) ∧
      Layers.Controlled s.original ((s.P:ℝ)^10) (L i))
    (order : ∀ i j, i < j → ∀ x ∈ L i, ∀ y ∈ L j, Commute x y) :
    (n:ℝ)*s.ℓ ≤ 10^250*s.W := by
  have lo := (count_specs large).1
  let _ : NeZero (testCount s) := ⟨by omega⟩
  choose x μ short supp gain using fun i =>
    Count.label large d (L i) (setup i).1 (setup i).2.1 (setup i).2.2
  let X (i : Fin n) (a : Fin (testCount s)) := d.M (x i a)
  have ux (i a) : X i a ∈ unitaryGroup d.I ℂ := d.unit _
  have p := s.Pp
  apply Count.finish large d nl
  refine common_sum μ (fun _ z => (d.M z)ᴴ) X (fun i => commonOmega (X i))
    (by positivity) (by positivity) (div_le_self zero_le_one (one_le_pow₀ s.P1)) (Count.room nl)
    (fun _ z => Unitary.star_mem (d.unit z)) ux ?_ (fun i => common_state (ux i))
    ?_ (fun i _ h _ t => common_close (ux i) h t) gain
  · intro i j lt a z hz
    exact Count.ordered d (short i a).2 (supp j z hz).2
      (order _ _ lt _ (short i a).1 _ (supp j z hz).1)
  intro i b c
  exact congrArg (fun M => M b c) (common_right (ux i))

end BabaiDiameter.LogLog.Quantum
