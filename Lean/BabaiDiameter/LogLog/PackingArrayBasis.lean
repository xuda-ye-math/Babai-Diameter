import BabaiDiameter.LogLog.PackingPhase

/-! Diagonalization of the commuting test family, with simultaneous transport
of the state and of the representation used for arbitrary group elements. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Spectral
open Matrix Real Finset HS Quantum Diagonal
open scoped Classical commutatorElement ComplexOrder MatrixOrder

structure Data {G I : Type} [Group G] [Fintype I] [DecidableEq I] (V : BallSystem G)
    (U : G →* Matrix I I ℂ) (ρ : Matrix I I ℂ) (k d T δ : ℝ) : Prop where
  uni : ∀ x, U x ∈ unitaryGroup I ℂ
  st : State ρ
  big : 10^30 ≤ k
  dp : 1 ≤ d
  size : log (4*d) ≤ k^2/10
  room : k^1000000 ≤ T
  rank : (ρ.rank:ℝ) ≤ 2*d
  move : ∀ x ∈ V.sets T, (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm ≤ 1/T
  gap : 1/k^2 ≤ δ
  small : δ ≤ 1
  sep : ∀ x ∈ V.sets T, x ≠ 1 → δ/3 ≤ ((U x-1)*CFC.sqrt ρ).frobeniusNorm

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] {V : BallSystem G}
    {U : G →* Matrix I I ℂ} {ρ : Matrix I I ℂ} {k d T δ : ℝ} {Z : Finset G}

private theorem spectral (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (Z : Finset G) (comm : ∀ x ∈ Z, ∀ y ∈ Z, Commute x y) :
    ∃ W ∈ unitaryGroup I ℂ, ∃ p : Z → I → ℂ, ∀ x : Z, coord W (U x) = diagonal (p x) := by
  let F := fun t : Z × Bool =>
    if t.2 then U t.1+(U t.1)ᴴ else Complex.I • (U t.1-(U t.1)ᴴ)
  have herm : ∀ t, (F t).IsHermitian := by
    rintro ⟨x,_|_⟩
    · change (Complex.I • (U x-(U x)ᴴ))ᴴ = _
      rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,conjTranspose_sub,
        conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]
      rfl
    · change (U x+(U x)ᴴ)ᴴ = U x+(U x)ᴴ
      rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  have adj (x : G) : (U x)ᴴ = U x⁻¹ :=
    left_inv_eq_right_inv (show (U x)ᴴ*U x = 1 from (uni x).1)
      (by rw [← map_mul,mul_inv_cancel,map_one])
  have part (t : Z × Bool) (A : Matrix I I ℂ) (u : Commute (U t.1) A)
      (v : Commute (U t.1.val⁻¹) A) : Commute (F t) A := by
    rw [← adj] at v
    unfold F
    split
    · exact u.add_left v
    · exact (u.sub_left v).smul_left _
  have pair (r t : Z × Bool) : F r * F t = F t * F r := by
    have l := comm r.1 r.1.property t.1 t.1.property
    exact (part t (F r)
      (part r (U t.1) (l.map U) (l.inv_left.map U)).symm
      (part r (U t.1.val⁻¹) (l.inv_right.map U) (l.inv_right.inv_left.map U)).symm).symm.eq
  obtain ⟨W,un,p,z⟩ := exists_simultaneous_diagonalization herm pair
  have off (x : Z) (i j : I) (ne : i ≠ j) : coord W (U x) i j = 0 := by
    have van (t : Z × Bool) : coord W (F t) i j = 0 := by
      rw [coord,(z t).conj_eq,diagonal_apply_ne _ ne]
    have a := van (x,true)
    have b := van (x,false)
    simp only [F,ite_true,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,coord] at a
    simp only [F,Bool.false_eq_true,ite_false,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,coord] at b
    have eq := (mul_eq_zero.mp b).resolve_left Complex.I_ne_zero
    unfold coord
    linear_combination (a+eq)/2
  refine ⟨W,un,fun x i => coord W (U x) i i,?_⟩
  intro x
  ext i j
  by_cases e : i = j
  · subst j; rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ e,off x _ _ e]

theorem Data.diagonal (h : Data V U ρ k d T δ) (Z : Finset G)
    (comm : ∀ x ∈ Z, ∀ y ∈ Z, Commute x y) :
    ∃ (W : G →* Matrix I I ℂ) (σ : Matrix I I ℂ) (p : Z → I → ℂ),
      Data V W σ k d T δ ∧ (∀ x i, ‖p x i‖ = 1) ∧ ∀ x : Z, W x = Matrix.diagonal (p x) := by
  obtain ⟨P,u,p,e⟩ := spectral U h.uni Z comm
  have id : coord P 1 = 1 := by
    rw [coord,Matrix.mul_one]
    exact u.1
  let W : G →* Matrix I I ℂ :=
    { toFun := fun x => coord P (U x)
      map_one' := (congrArg (coord P) (map_one U)).trans id
      map_mul' := fun x y => by rw [map_mul,coord_mul u] }
  have law (x : G) : W x ∈ unitaryGroup I ℂ := coord_unit u (h.uni x)
  have up : Pᴴ ∈ unitaryGroup I ℂ := Unitary.star_mem u
  have sqrt : CFC.sqrt (coord P ρ) = coord P (CFC.sqrt ρ) := by
    apply CFC.sqrt_unique
    · rw [← coord_mul u,CFC.sqrt_mul_sqrt_self _ h.st.1.nonneg]
    · exact ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).conjTranspose_mul_mul_same P).nonneg
  have sub (X Y : Matrix I I ℂ) : coord P (X-Y) = coord P X - coord P Y := by
    rw [coord,Matrix.mul_sub,Matrix.sub_mul]; rfl
  have norm (X : Matrix I I ℂ) : (coord P X).frobeniusNorm = X.frobeniusNorm := by
    rw [coord,frobeniusNorm_mul_coisometry _ (show P*Pᴴ = 1 from u.2),isometry up]
  refine ⟨W,coord P ρ,p,⟨law,?_,h.big,h.dp,h.size,h.room,?_,?_,h.gap,h.small,?_⟩,
    fun x => diag_unit.mp ((e x) ▸ law x),e⟩
  · simpa only [coord,conjTranspose_conjTranspose] using h.st.conj up
  · exact (Nat.cast_le.mpr ((rank_mul_le_left _ P).trans (rank_mul_le_right Pᴴ ρ))).trans h.rank
  · intro x hx
    rw [sqrt]
    change (coord P _ * coord P (U x) - coord P (U x) * coord P _).frobeniusNorm ≤ _
    rw [← coord_mul u,← coord_mul u,← sub,norm]
    exact h.move x hx
  · intro x hx nx
    rw [sqrt]
    change δ/3 ≤ ((coord P (U x)-1)*coord P (CFC.sqrt ρ)).frobeniusNorm
    rw [← id,← sub,← coord_mul u,norm]
    exact h.sep x hx nx

end BabaiDiameter.LogLog.Packing.Spectral
