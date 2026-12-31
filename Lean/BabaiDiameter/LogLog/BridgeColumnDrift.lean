import BabaiDiameter.LogLog.BridgeColumnMoment

/-! Insert a prefix one letter at a time. At each step the vector on
the input side may depend on the random index. The adjoint on the
other side is fixed and its second moment is controlled by the proxy. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Real Vtlean.NonVN
open scoped RealInnerProductSpace

namespace Column

variable {G ι : Type} [Group G]

variable {d : ℕ} {μ : Law ι} {b : ι → E d} {ε τ : ℝ}

theorem centered [Fintype ι] (v : ι → E d)
    (center : ∀ i, b i = v i - ∑ j, μ.mass j • v j) :
    μ.ex (fun i => ⟪v i,b i⟫) = μ.ex (fun i => ‖b i‖^2) := by
  let m := ∑ j, μ.mass j • v j
  have zero : ∑ i, μ.mass i • b i = 0 := by
    simp only [center,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,μ.sum_mass,
      one_smul,sub_self]
  have low : μ.ex (fun i => ⟪m,b i⟫) = 0 := by
    rw [Law.ex_eq_sum_mass]
    simp only [← real_inner_smul_right,← inner_sum,zero,inner_zero_right]
  have eq : μ.ex (fun i => ‖b i‖^2) =
      μ.ex (fun i => ⟪v i,b i⟫ - ⟪m,b i⟫) := by
    apply μ.ex_congr
    intro i
    rw [← inner_sub_left,← show b i = v i - m from center i,real_inner_self_eq_norm_sq]
  rw [eq,Law.ex_sub,low,sub_zero]

theorem small_inner (prox : Proxy μ b (τ/2)) (tp : 0 < τ)
    (A : E d →L[ℝ] E d) (err : √(hs2 A) ≤ ε) (v : ι → E d) (size : ∀ i, ‖v i‖ ≤ 1) :
    |μ.ex (fun i => ⟪A (v i),b i⟫)| ≤ ε * √τ := by
  let T := ContinuousLinearMap.adjoint A
  have inner (i : ι) : |⟪A (v i),b i⟫| ≤ ‖T (b i)‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (size i))
  apply ((μ.abs_ex_le _).trans (μ.ex_mono inner)).trans
  obtain ⟨ep,h⟩ := Real.sqrt_le_iff.mp err
  apply le_of_sq_le_sq _ (mul_nonneg ep (Real.sqrt_nonneg τ))
  apply ((μ.ex_sq_le _).trans (prox.second_sharp T)).trans
  unfold T
  rw [mul_pow,Real.sq_sqrt tp.le,hs2_adjoint,mul_comm]
  exact mul_le_mul h (by linarith only [tp]) (by positivity) (sq_nonneg _)

variable (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (C : E d →L[ℝ] E d) (w : E d)
  (μ : Law ι) (y : ι → G) (b : ι → E d)

def value (p : G) := μ.ex fun i => ⟪C (U (p*y i) w),b i⟫

variable {B : Finset G} (wp : ‖w‖ ≤ 1) (tp : 0 < τ)
  (err : ∀ g ∈ B, √(hs2 (C.comp (U g).toContinuousLinearMap - C)) ≤ ε)
  (prox : Proxy μ b (τ/2))

include wp tp err prox

theorem step (g : G) (hg : g ∈ B) (p : G) :
    |value U C w μ y b (g*p) - value U C w μ y b p| ≤ ε * √τ := by
  have h := small_inner prox tp _ (err _ hg) (fun i => U (p*y i) w)
    (fun i => ((U _).norm_map _).trans_le wp)
  rw [value,value,← Law.ex_sub]
  have e (i : ι) : U (g*p*y i) w = U g (U (p*y i) w) := by
    rw [mul_assoc,map_mul]
    rfl
  simp only [← inner_sub_left,e]
  exact h

theorem word (l : List G) (letters : ∀ g ∈ l, g ∈ B ∨ g⁻¹ ∈ B) :
    value U C w μ y b 1 - value U C w μ y b l.prod ≤ l.length * (ε * √τ) := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.forall_mem_cons] at letters
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    have diff : |value U C w μ y b (g*l.prod) - value U C w μ y b l.prod| ≤ ε * √τ := by
      rcases letters.1 with h|h
      · exact step U C w μ y b wp tp err prox _ h _
      have he := step U C w μ y b wp tp err prox _ h (g*l.prod)
      rwa [inv_mul_cancel_left,abs_sub_comm] at he
    linarith only [ih letters.2,(abs_le.mp diff).1]

theorem drift [Fintype ι] (en : 0 ≤ ε) (N : ℕ)
    (center : ∀ i, b i = C (U (y i) w) - ∑ j, μ.mass j • C (U (y j) w))
    (p : G) (hp : p ∈ ball B N) :
    μ.ex (fun i => ‖b i‖^2) - N*ε*√τ ≤ value U C w μ y b p := by
  obtain ⟨l,letters,len,rfl⟩ := (mem_ball_iff (Nat.cast_nonneg _)).mp hp
  have h := (word U C w μ y b wp tp err prox l letters).trans
    (mul_le_mul_of_nonneg_right len (mul_nonneg en (Real.sqrt_nonneg _)))
  have start : value U C w μ y b 1 = μ.ex (fun i => ‖b i‖^2) := by
    simp only [value,one_mul]
    exact centered _ center
  linarith only [h,start]

end Column
end BabaiDiameter.LogLog.Bridge
