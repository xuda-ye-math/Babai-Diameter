import BabaiDiameter.LogLog.QuantumBandBounds

/-! A spectral band at controlled relative density, with a single
threshold valid for every approximately commuting unitary. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Band

variable {ι : Type} [Fintype ι] {d L K : ℝ}

theorem cut_count {a : ι → ℝ} {v θ : ℝ} (vp : 0 < v)
    (lo : √v/2 ≤ θ) (hi : θ ≤ √v) :
    above a v ≤ (univ.filter fun i => cut θ (a i) ≠ 0).card ∧
    (univ.filter fun i => cut θ (a i) ≠ 0).card ≤ (univ.filter fun i => a i ≠ 0).card := by
  constructor
  · apply card_le_card
    intro i hi'
    have h := hi.trans (sqrt_le_sqrt (mem_filter.mp hi').2)
    exact mem_filter.mpr ⟨mem_univ _,by simp [cut,h]⟩
  apply card_le_card
  intro i hi'
  refine mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hi').2 ?_⟩
  have p : 0 < θ := lt_of_lt_of_le (by positivity) lo
  simp [cut,e,not_le_of_gt p]

theorem cut_bound {v θ x r : ℝ} (vp : 0 < v) (xp : 0 ≤ x)
    (lp : 1 ≤ L) (rp : 0 ≤ r) (lo : √v/2 ≤ θ) (mass : 1 ≤ 6*(1+log L)*v*r) :
    cut θ x ≤ 1000*(1+log L)*r*x := by
  have p := log_nonneg lp
  unfold cut
  split
  next h =>
    have t := mul_le_mul_of_nonneg_left (high vp xp lo h)
      (by positivity : 0 ≤ 1000*(1+log L)*r)
    linarith only [t,mass]
  positivity

end Band

theorem band {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (st : State ρ) {d L K : ℝ} (rank : (ρ.rank:ℝ) ≤ d) (dp : 1 ≤ d)
    (lp : 1 ≤ L) (density : d*ρ.opNorm ≤ L)
    (large : 10^20 ≤ K) (size : log L ≤ K^2) :
    ∃ P : Matrix ι ι ℂ, IsStarProjection P ∧ 1 ≤ P.rank ∧ (P.rank:ℝ) ≤ d ∧
      P ≤ (1000*(1+log L)*(P.rank:ℝ)) • ρ ∧
      ∀ U : Matrix ι ι ℂ, U ∈ unitaryGroup ι ℂ →
      (CFC.sqrt ρ*U-U*CFC.sqrt ρ).frobeniusNorm^2 ≤ 1/K^240 →
      (P*U-U*P).frobeniusNorm^2 ≤ (P.rank:ℝ)/K^60 := by
  let V := st.1.isHermitian.eigenvectors
  let a := st.1.isHermitian.eigenvalues
  have da : ρ.IsDiagonalization V a := st.1.isHermitian.isDiagonalization
  have nn := da.posSemidef_iff.mp st.1
  have total : ∑ i, a i = 1 := by rw [← da.re_trace_eq,RCLike.re_to_complex,st.re]
  have cap (i : ι) : d*a i ≤ L := by
    have e := (st.1.opNorm_le_iff_le_smul_one (opNorm_nonneg _)).mp le_rfl
    exact (mul_le_mul_of_nonneg_left (da.le_smul_one_iff.mp e i) (zero_le_one.trans dp)).trans density
  rw [da.rank_eq] at rank
  obtain ⟨v,vp,high⟩ := Band.mass a total rank dp lp cap
  obtain ⟨m,mp,ml,mh⟩ := Band.mesh large
  obtain ⟨θ,lo,hi,charge⟩ := Band.grid a nn total vp mp
  let P := cfc (Band.cut θ) ρ
  have pd : P.IsDiagonalization V (fun i => Band.cut θ (a i)) := da.cfc _
  obtain ⟨lower,upper⟩ := Band.cut_count (a:=a) vp lo hi
  have n := log_nonneg lp
  have pay : 1 ≤ 6*(1+log L)*v*(P.rank:ℝ) := by
    rw [pd.rank_eq]
    exact high.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lower) (by positivity))
  refine ⟨P,pd.isProjection_iff.mpr ?_,?_,?_,?_,?_⟩
  · intro i
    unfold Band.cut
    split <;> simp
  · by_contra! h
    have e : P.rank = 0 := by omega
    norm_num [e] at pay
  · rw [pd.rank_eq]
    exact (Nat.cast_le.mpr upper).trans rank
  · apply (pd.le_iff (da.smul _)).mpr
    exact fun i => Band.cut_bound vp (nn i) lp (by positivity) lo pay
  intro U hu small
  have pm : 0 < (m:ℝ) := Nat.cast_pos.mpr mp
  apply Band.absorb vp (by positivity) large size pay ml mh
  apply (Band.comm_bound da st.1 vp pm lo hu).trans
  exact add_le_add (mul_le_mul_of_nonneg_left charge (by norm_num))
    (mul_le_mul_of_nonneg_left small (by positivity))

end BabaiDiameter.LogLog.Quantum
