import BabaiDiameter.LogLog.PackingConjDetection

/-! A common eigenbasis for the required part of the group representation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Conj

variable {G I J : Type} {k d M T : ℝ}

variable [Group G] [Fintype I] [DecidableEq I] {U : G →* Matrix I I ℂ}

theorem simultaneous (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (F : Finset G)
    (comm : ∀ x ∈ F, ∀ y ∈ F, Commute x y) :
    ∃ W ∈ unitaryGroup I ℂ, ∀ x ∈ F, ∃ z : I → ℂ, W * U x * Wᴴ = diagonal z := by
  let H (x : F) := U x.val+(U x.val)ᴴ
  let K (x : F) := Complex.I • ((U x.val)ᴴ-U x.val)
  let A : Bool × F → Matrix I I ℂ := fun p => if p.1 then H p.2 else K p.2
  have herm (p : Bool × F) : (A p).IsHermitian := by
    unfold A
    split
    · unfold H
      rw [Matrix.IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
    unfold K
    rw [Matrix.IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_I,
      conjTranspose_sub,conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]
  have h (x : F) (y : G) (l : Commute x.val y) (b : Bool) :
      Commute (A (b,x)) (U y) := by
    have r := l.map U
    have s : Commute (U x.val)ᴴ (U y) := by rw [Plateau.unit_inv uni]; exact l.inv_left.map U
    cases b
    · exact (s.sub_left r).smul_left Complex.I
    exact r.add_left s
  have pairs (p l : Bool × F) : A p * A l = A l * A p := by
    obtain ⟨b,x⟩ := p
    obtain ⟨c,y⟩ := l
    have eq := comm _ x.property _ y.property
    have r := h x y eq b
    have s : Commute (A (b,x)) (U y.val)ᴴ := by
      rw [Plateau.unit_inv uni]
      exact h x _ eq.inv_right b
    cases c
    · exact ((s.sub_right r).smul_right Complex.I).eq
    exact (r.add_right s).eq
  obtain ⟨V,hv,d,t⟩ := exists_simultaneous_diagonalization herm pairs
  have starV : Vᴴ ∈ unitaryGroup I ℂ := by
    apply mem_unitaryGroup_iff.mpr
    change Vᴴ*Vᴴᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff'.mp hv
  refine ⟨Vᴴ,starV,fun x hx => ?_⟩
  let y : F := ⟨x,hx⟩
  have eq : U x = (1/2:ℂ) • (H y+Complex.I • K y) := by
    dsimp only [H,K,y]
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,neg_sub,sub_eq_add_neg,add_add_add_comm,
      add_neg_cancel,add_zero,← two_smul ℂ,smul_smul]
    norm_num
  have l : Vᴴ*H y*V = diagonal (fun i => (d (true,y) i : ℂ)) := (t (true,y)).conj_eq
  have k : Vᴴ*K y*V = diagonal (fun i => (d (false,y) i : ℂ)) := (t (false,y)).conj_eq
  refine ⟨(1/2:ℂ) • (fun i => (d (true,y) i:ℂ)+Complex.I*(d (false,y) i:ℂ)),?_⟩
  rw [conjTranspose_conjTranspose,eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,l,k,← diagonal_smul Complex.I,diagonal_add,← diagonal_smul]
  rfl

def turn (W X : Matrix I I ℂ) := W*X*Wᴴ

variable {W : Matrix I I ℂ} (hw : W ∈ unitaryGroup I ℂ)

include hw in
theorem turn_mul (X Y : Matrix I I ℂ) : turn W X * turn W Y = turn W (X*Y) := by
  have iso : Wᴴ*W = 1 := mem_unitaryGroup_iff'.mp hw
  unfold turn
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Wᴴ W,iso,Matrix.mul_one,
    Matrix.mul_assoc W X Y]

omit [DecidableEq I] in
theorem turn_sub (X Y : Matrix I I ℂ) : turn W X - turn W Y = turn W (X-Y) := by
  unfold turn
  rw [Matrix.mul_sub,Matrix.sub_mul]

omit [DecidableEq I] in
theorem turn_adj (X : Matrix I I ℂ) : (turn W X)ᴴ = turn W Xᴴ := by
  unfold turn
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

include hw in
theorem turn_one : turn W 1 = 1 := by
  rw [turn,Matrix.mul_one]
  exact mem_unitaryGroup_iff.mp hw

def rotated (U : G →* Matrix I I ℂ) {W : Matrix I I ℂ} (hw : W ∈ unitaryGroup I ℂ) :
    G →* Matrix I I ℂ where
  toFun g := turn W (U g)
  map_one' := by rw [map_one,turn_one hw]
  map_mul' := by intro x y; rw [map_mul,turn_mul hw]

theorem rotated_unit (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (x : G) :
    rotated U hw x ∈ unitaryGroup I ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  change (turn W (U x))ᴴ * turn W (U x) = 1
  rw [turn_adj,turn_mul hw,show (U x)ᴴ*U x = 1 from mem_unitaryGroup_iff'.mp (uni x),turn_one hw]

theorem phases (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (F : Finset G)
    (di : ∀ x ∈ F, ∃ z : I → ℂ, U x = diagonal z) :
    ∃ w : I → G → ℂ, (∀ i g, ‖w i g‖ = 1) ∧ ∀ x ∈ F, U x = diagonal (fun i => w i x) := by
  let w := fun (i : I) (x : G) => if x ∈ F then U x i i else 1
  refine ⟨w,?_,?_⟩
  · intro i x
    by_cases h : x ∈ F
    · obtain ⟨z,e⟩ := di x h
      have f : U x*(U x)ᴴ = 1 := mem_unitaryGroup_iff.mp (uni x)
      rw [e] at f
      have n := congrFun₂ f i i
      rw [diagonal_mul,conjTranspose_apply,diagonal_apply_eq,one_apply_eq] at n
      have u := congrArg norm n
      rw [norm_mul,norm_star,norm_one,← sq] at u
      simp only [w,h,ite_true,e,diagonal_apply_eq]
      rw [← Real.sqrt_sq (norm_nonneg _),u,Real.sqrt_one]
    simp [w,h]
  intro x h
  obtain ⟨z,e⟩ := di x h
  simp only [w,h,ite_true,e,diagonal_apply_eq]

theorem change_basis {ρ : Matrix I I ℂ}
    (st : State ρ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (F : Finset G) (comm : ∀ x ∈ F, ∀ y ∈ F, Commute x y) :
    ∃ (R : G →* Matrix I I ℂ) (σ : Matrix I I ℂ) (w : I → G → ℂ),
      (∀ x, R x ∈ unitaryGroup I ℂ) ∧ State σ ∧ σ.rank ≤ ρ.rank ∧
      (∀ i g, ‖w i g‖ = 1) ∧ (∀ x ∈ F, R x = diagonal (fun i => w i x)) ∧
      (∀ x, (CFC.sqrt σ*R x-R x*CFC.sqrt σ).frobeniusNorm =
        (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm) ∧
      (∀ x, (R x*σ*(R x)ᴴ-σ).traceNorm = (U x*ρ*(U x)ᴴ-ρ).traceNorm) ∧
      (∀ x, ((R x-1)*CFC.sqrt σ).frobeniusNorm = ((U x-1)*CFC.sqrt ρ).frobeniusNorm) := by
  obtain ⟨V,u,diag⟩ := simultaneous uni F comm
  have iso : Vᴴ*V = 1 := mem_unitaryGroup_iff'.mp u
  have sq : CFC.sqrt (turn V ρ) = turn V (CFC.sqrt ρ) := Plateau.conjugate st u
  have unit := rotated_unit u uni
  obtain ⟨w,uw,e⟩ := phases unit F diag
  refine ⟨rotated U u,turn V ρ,w,unit,st.conj u,
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _),uw,e,?_,?_,?_⟩
  · intro x
    change (CFC.sqrt (turn V ρ)*turn V (U x)-turn V (U x)*CFC.sqrt (turn V ρ)).frobeniusNorm = _
    rw [sq,turn_mul u,turn_mul u,turn_sub]
    exact frobeniusNorm_isometry_conj iso _
  · intro x
    change (turn V (U x)*turn V ρ*(turn V (U x))ᴴ-turn V ρ).traceNorm = _
    rw [turn_adj,turn_mul u,turn_mul u,turn_sub]
    exact traceNorm_isometry_conj iso _
  intro x
  change ((turn V (U x)-1)*CFC.sqrt (turn V ρ)).frobeniusNorm = _
  rw [sq,← turn_one u,turn_sub,turn_mul u,turn_one u]
  exact frobeniusNorm_isometry_conj iso _

end Conj
end BabaiDiameter.LogLog.Packing
