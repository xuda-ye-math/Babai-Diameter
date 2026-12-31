import BabaiDiameter.LogLog.PackingConjMetric

/-! Rank-weighted spectral blocks leave at most four times the rank budget
many representatives. Their phases can be the block predictions themselves. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Conj

variable {G I J : Type} {k d M T : ℝ}

variable [Fintype I] {ρ : Matrix I I ℂ}

def weights (st : State ρ) : Law I :=
  Law.ofMass (Cluster.weight ρ) (Cluster.weight_pos st) (Cluster.weight_sum st)

theorem mass (st : State ρ) (i : I) : (weights st).mass i = (ρ i i).re :=
  Law.mass_ofMass _ _ _ _

theorem expectation (st : State ρ) (f : I → ℝ) :
    (weights st).ex f = ∑ i, (ρ i i).re*f i :=
  Law.ex_ofMass _ _ _ _

private theorem empty [DecidableEq I] [Fintype J] (st : State ρ) (b : I → J) (Q : J → Matrix I I ℂ) :
    ((weights st).map b).pr (fun j => (Q j).rank = 0) ≤
      ∑ j, ((1-Q j)*mask b j*CFC.sqrt ρ).frobeniusNorm^2 := by
  rw [Law.pr_eq_sum,sum_filter]
  apply sum_le_sum
  intro j _
  split
  · next h =>
      rw [Law.mass_map,Law.pr_eq_sum,sum_filter,← Cluster.empty_loss st b Q j h]
      simp only [mass,Cluster.cell]
      exact le_rfl
  · exact sq_nonneg _

private theorem compress [Fintype J] (p : Law I) (b : I → J) (Q : J → Matrix I I ℂ)
    (bound : ∑ j, ((Q j).rank:ℝ) ≤ 4*d) {r : ℝ} (rp : r < 1)
    (loss : (p.map b).pr (fun j => (Q j).rank = 0) ≤ r) :
    ∃ (D : Type) (_ : Fintype D) (τ : I → D) (ι : D → J),
      (Fintype.card D:ℝ) ≤ 4*d ∧ (∀ l, 0 < (p.map τ).mass l) ∧
      p.pr (fun i => ι (τ i) ≠ b i) ≤ r := by
  let D := (p.map b).support.filter (fun j => (Q j).rank ≠ 0)
  obtain ⟨j,hj,h⟩ := (p.map b).exists_not_of_pr_lt_one (loss.trans_lt rp)
  let τ : I → D := fun i =>
    if h' : b i ∈ D then ⟨b i,h'⟩ else ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
  have ok (i : I) (hi : b i ∈ D) : (τ i).val = b i := by simp only [τ,dite_eq_left hi]
  refine ⟨D,inferInstance,τ,Subtype.val,?_,?_,?_⟩
  · rw [Fintype.card_coe]
    calc
      (D.card:ℝ) = ∑ _ ∈ D, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ D, ((Q j).rank:ℝ) := by
        apply sum_le_sum
        intro u hu
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hu).2
      _ ≤ ∑ j, ((Q j).rank:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ _ := bound
  · intro l
    obtain ⟨i,hi,e⟩ := Law.mem_support_map.mp (mem_filter.mp l.property).1
    apply Law.mass_pos
    exact Law.mem_support_map.mpr ⟨i,hi,Subtype.ext ((ok i (e.symm ▸ l.property)).trans e)⟩
  · rw [Law.pr_map] at loss
    refine le_trans (p.pr_mono_support ?_) loss
    intro i hi bad
    by_contra h'
    exact bad (ok i (mem_filter.mpr ⟨Law.mem_support_map.mpr ⟨i,hi,rfl⟩,h'⟩))

theorem representatives [DecidableEq I] [Fintype G] (st : State ρ) (μ : Law G) (w : I → G → ℂ)
    (unit : ∀ i g, ‖w i g‖ = 1) {m r : ℝ} (big : 10^10 ≤ m)
    (rank : (ρ.rank:ℝ) ≤ 2*d) (size : log (4*d) ≤ m)
    (rp : 0 < r) (rs : r < 1) (budget : 100/m ≤ r^3)
    (move : ∀ x ∈ μ.support, (CFC.sqrt ρ * diagonal (fun i => w i x) -
      diagonal (fun i => w i x) * CFC.sqrt ρ).frobeniusNorm ≤ 1/m^300) :
    ∃ (D : Type) (_ : Fintype D) (τ : I → D) (W : D → G → ℂ),
      (Fintype.card D:ℝ) ≤ 4*d ∧ (∀ l, 0 < ((weights st).map τ).mass l) ∧
      (∀ l x, ‖W l x‖ = 1) ∧
      (weights st).pr (fun i => ¬phaseDistance μ (w i) (W (τ i)) ≤ r) ≤ 2*r := by
  obtain ⟨J,ft,b,Q,ζ,_,_,bound,uz,_,leak,fit⟩ :=
    blocks ρ st (fun x : μ.support => fun i => w i x.val)
      (fun _ i => unit i _) big rank size (fun x => move x x.property)
  let z (j : J) (g : G) := if h : g ∈ μ.support then ζ j ⟨g,h⟩ else 1
  have loss : 1/m^30 ≤ r := by
    have mp : 1 ≤ m := by linarith
    calc
      _ ≤ 1/m := one_div_le_one_div_of_le (zero_lt_one.trans_le mp) (le_self_pow₀ mp (by decide))
      _ ≤ 100/m := div_le_div_of_nonneg_right (by norm_num) (by linarith)
      _ ≤ r^3 := budget
      _ ≤ r := pow_le_of_le_one rp.le rs.le (by decide)
  obtain ⟨D,fd,τ,ι,count,pp,bad⟩ := compress (weights st) b Q bound rs
    ((empty st b Q).trans (leak.trans loss))
  refine ⟨D,fd,τ,fun l => z (ι l),count,pp,?_,?_⟩
  · intro l x
    dsimp only [z]
    split
    · exact uz _ _
    exact norm_one
  have avg : (weights st).ex (fun i => phaseDistance μ (w i) (z (b i)) ^ 2) ≤ r^3 := by
    simp only [phase_sq]
    rw [Law.ex_comm (weights st) μ (fun i x => ‖w i x - z (b i) x‖^2)]
    refine le_trans (μ.ex_le_const_support ?_) budget
    intro x hx
    rw [expectation]
    simpa only [z,dite_eq_left hx] using fit ⟨x,hx⟩
  rw [two_mul]
  refine le_trans ((weights st).pr_le_add ?_) (add_le_add bad (discard rp avg))
  intro i h
  by_cases e : ι (τ i) = b i
  · exact Or.inr (fun t => h (by dsimp only; rw [e]; exact t.2))
  exact Or.inl e

end Conj
end BabaiDiameter.LogLog.Packing
