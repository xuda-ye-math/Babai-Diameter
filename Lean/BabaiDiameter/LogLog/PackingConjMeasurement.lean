import BabaiDiameter.LogLog.PackingConjRecords

/-! Intertwining the diagonal labels controls their observation laws without
any assumption that the state itself is diagonal. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Conj

variable {G I J : Type} {k d M T : ℝ}

variable [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

private def indicator (E : I → Prop) := diagonal (fun i => if E i then (1:ℂ) else 0)

private theorem probability (st : State ρ) (E : I → Prop) :
    (weights st).pr E = (indicator E * ρ).trace.re := by
  rw [Law.pr_eq_sum,sum_filter]
  unfold indicator
  simp only [Matrix.trace,diag_apply,Complex.re_sum,diagonal_mul,mass]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : E i <;> simp [h]

theorem observation (st : State ρ) (W : Matrix I I ℂ) (uni : W ∈ unitaryGroup I ℂ)
    (a b : I → J) (match' : ∀ i j, W j i ≠ 0 → b j = a i) (E : J → Prop) :
    (weights st).pr (fun i => E (a i)) - (weights st).pr (fun i => E (b i)) ≤
      (W * ρ * Wᴴ-ρ).traceNorm := by
  let A := indicator (fun i => E (a i))
  let B := indicator (fun i => E (b i))
  have op : B.opNorm ≤ 1 := by
    apply opNorm_diagonal_le zero_le_one
    intro i
    split <;> simp
  have eq : B*W = W*A := by
    ext j i
    unfold B A indicator
    rw [diagonal_mul,mul_diagonal]
    by_cases h : W j i = 0
    · rw [h,mul_zero,zero_mul]
    simp only [match' i j h,mul_comm]
  have iso : Wᴴ*W = 1 := mem_unitaryGroup_iff'.mp uni
  have e : (B*(W*ρ*Wᴴ)).trace = (A*ρ).trace := by
    rw [trace_mul_cycle',← Matrix.mul_assoc B,eq,← Matrix.mul_assoc,← Matrix.mul_assoc,iso,
      Matrix.one_mul]
  rw [probability,probability]
  have h := Matrix.re_trace_mul_le_traceNorm op (W*ρ*Wᴴ-ρ)
  rw [RCLike.re_to_complex,Matrix.mul_sub,trace_sub,e,Complex.sub_re] at h
  exact h

variable [Group G] {U : G →* Matrix I I ℂ} {w : I → G → ℂ}

theorem intertwine (g : G) (C : Finset G)
    (diag : ∀ x ∈ C, U x = diagonal (fun i => w i x))
    (shifted : ∀ x ∈ C, U (g⁻¹*x*g) = diagonal (fun i => shift w g i x))
    (i j : I) (nz : U g j i ≠ 0) :
    (fun x : C => w j x.val) = (fun x : C => shift w g i x.val) := by
  funext x
  have eq : U x * U g = U g * U (g⁻¹*x*g) := by
    rw [← map_mul,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  rw [diag x x.property,shifted x x.property] at eq
  have l := congrFun₂ eq j i
  rw [diagonal_mul,mul_diagonal,mul_comm (U g j i)] at l
  exact mul_right_cancel₀ nz l

theorem measure (st : State ρ) (V : BallSystem G) (μ : Law G) (A C : Finset G)
    (inc : ∀ x, x ∈ μ.support ∨ x ∈ A → x ∈ C)
    (inc' : ∀ g ∈ V.sets (2*M), ∀ x, x ∈ μ.support ∨ x ∈ A → g⁻¹*x*g ∈ C)
    (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (diag : ∀ x ∈ C, U x = diagonal (fun i => w i x))
    (shifted : ∀ g ∈ V.sets (2*M), ∀ x ∈ C, U (g⁻¹*x*g) = diagonal (fun i => shift w g i x))
    {r : ℝ} (tv : ∀ g ∈ V.sets (2*M), (U g*ρ*(U g)ᴴ-ρ).traceNorm ≤ r)
    (g : G) (hg : g ∈ V.sets (2*M)) (h : G) (hh : h ∈ V.sets (2*M))
    (hp : h*g ∈ V.sets (2*M)) :
    ∃ ν : Law (I × I × I), ν.map Prod.fst = weights st ∧ ν.map (fun x => x.2.1) = weights st ∧
      ν.map (fun x => x.2.2) = weights st ∧
      ν.pr (fun x => ¬ (Hit μ A w g x.1 x.2.1 ∧ Hit μ A w h x.2.1 x.2.2 ∧
        Hit μ A w (h*g) x.1 x.2.2)) ≤ 2*r := by
  let a (g : G) (i : I) (x : C) := shift w g i x.val
  let b (i : I) (x : C) := w i x.val
  have close (u : G) (hu : u ∈ V.sets (2*M)) (E : (C → ℂ) → Prop) :
      (weights st).pr (fun i => E (a u i)) - (weights st).pr (fun i => E (b i)) ≤ r :=
    (observation st (U u) (uni u) (a u) b (intertwine u C diag (shifted u hu)) E).trans (tv u hu)
  obtain ⟨ν,l,m,u,miss,f⟩ := triple (weights st) (a g) b (a (h*g)) (close g hg) (close _ hp)
  refine ⟨ν,l,m,u,?_⟩
  rw [two_mul]
  refine le_trans (ν.pr_le_add ?_) (add_le_add miss f)
  rintro ⟨i,j,l⟩ bad
  by_cases e : b j = a g i
  · refine Or.inr (fun t => bad ⟨?_,?_,?_⟩)
    · exact fun x hx => congrFun e ⟨x,inc x hx⟩
    · intro x hx
      change b l = a (h*g) i at t
      have r := congrFun e ⟨h⁻¹*x*h,inc' h hh x hx⟩
      change w j (h⁻¹*x*h) = w i (g⁻¹*(h⁻¹*x*h)*g) at r
      change w l x = w j (h⁻¹*x*h)
      rw [r]
      simpa only [b,a,shift,_root_.mul_inv_rev,mul_assoc] using congrFun t ⟨x,inc x hx⟩
    · exact fun x hx => congrFun t ⟨x,inc x hx⟩
  exact Or.inl e

end Conj
end BabaiDiameter.LogLog.Packing
