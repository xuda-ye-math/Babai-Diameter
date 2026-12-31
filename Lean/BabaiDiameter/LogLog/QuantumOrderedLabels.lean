import BabaiDiameter.LogLog.QuantumPositionGain

/-! Sum of ordered labels. The suffix product is fixed by the remaining
list, while the prefix law changes at every induction step. Their entropy
increments telescope to a total of at most four logarithms of the dimension. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker
open scoped commutatorElement

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]

namespace LabelData
variable {V : BallSystem G} {M : G → Matrix ι ι ℂ} {P C : ℝ}
  (d : LabelData V M P C)
include d

theorem telescope {ps : List (Position V M P C)} {ν : Law (Matrix ι ι ℂ)} {m : ℕ}
    (order : ps.Pairwise Position.Before) (r : Prior ps ν m)
    (len : (m:ℝ) + ps.length ≤ P) :
    (ps.map fun p => log (p.k:ℝ)).sum / (20*C) ≤
      2 * log (Fintype.card ι) - entropy (choi ν) + entropy (choi (d.tailLaw ps)) := by
  induction ps generalizing m ν with
  | nil =>
    rw [List.map_nil,List.sum_nil,zero_div]
    exact add_nonneg (sub_nonneg.mpr (choi_bounds r.unit).2) (choi_bounds (d.tail_unit [])).1
  | cons p ps ih =>
    rw [List.length_cons,Nat.cast_succ] at len
    have hm : (m:ℝ) ≤ P := by linarith [Nat.cast_nonneg (α:=ℝ) ps.length]
    have hl : (ps.length:ℝ) ≤ P := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    have gain := d.position_gain order hl r hm
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    have rest := ih tail (r.step d before) (by rw [Nat.cast_succ]; linarith)
    rw [List.map_cons,List.sum_cons,add_div]
    linarith only [gain,rest]

theorem ordered_list {ps : List (Position V M P C)}
    (order : ps.Pairwise Position.Before) (len : (ps.length:ℝ) ≤ P) :
    (ps.map fun p => log (p.k:ℝ)).sum ≤ 80*C*log (Fintype.card ι) := by
  have start := Prior.start ps
  have b := d.telescope order start (by simpa using len)
  have low := (choi_bounds start.unit).1
  have high := (choi_bounds (d.tail_unit ps)).2
  have c : 0 < C := zero_lt_one.trans_le d.cl
  have t : (ps.map fun p => log (p.k:ℝ)).sum / (20*C) ≤ 4 * log (Fintype.card ι) := by
    linarith only [b,low,high]
  exact ((div_le_iff₀ (by positivity : 0 < 20*C)).mp t).trans_eq (by ring)

end LabelData

theorem ordered_labels (V : BallSystem G) (M : G → Matrix ι ι ℂ) (P C : ℝ)
    (large : 10^30 ≤ P)
    (h : LocalModel (V.sets (P^(10^7:ℕ))) (1/P^(10^7:ℕ)) M)
    (dim : (Fintype.card ι:ℝ)^10 ≤ P) (size : log (Nat.card G) ≤ P)
    (cl : 1 ≤ C) (cu : C ≤ P)
    {n : ℕ} (ne : (n:ℝ) ≤ P) (p : Fin n → Position V M P C)
    (nested : ∀ i j, i < j → (p j).H ≤ (p i).H)
    (first : ∀ i j, i < j → ∀ a, ∀ g ∈ (p j).H,
      ⁅(p i).x a,g⁆ ∈ Subgroup.centralizer ((p i).D : Set G))
    (last : ∀ i j, i < j → ∀ a, (p i).x a ∈ Subgroup.centralizer ((p j).D : Set G)) :
    ∑ i, log (p i).k ≤ 80*C*log (Fintype.card ι) := by
  have d := LabelData.of_model large h dim size cl cu
  have order : (List.ofFn p).Pairwise Position.Before :=
    List.pairwise_ofFn.mpr fun i j lt => ⟨nested i j lt,first i j lt,last i j lt⟩
  have b := d.ordered_list order (by rwa [List.length_ofFn])
  rw [List.map_ofFn,List.sum_ofFn] at b
  exact b

end BabaiDiameter.LogLog.Quantum
