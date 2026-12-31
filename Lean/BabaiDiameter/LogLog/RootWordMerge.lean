import BabaiDiameter.LogLog.RootWordPacking

/-! Compute a commutator in the unitary group itself. The exact action
estimate costs only the leakage on the three inputs. The local model
contributes one product error for each of the seven multiplications. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.RootWord
open Matrix Real Vtlean.NonVN
open scoped Classical Matrix.Norms.L2Operator commutatorElement

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] {E : Matrix I I ℂ}

private theorem expansion (x y g : G) :
    [x,g,y,g⁻¹,x⁻¹,g,y⁻¹,g⁻¹].prod = ⁅x,g*y*g⁻¹⁆ := by
  simp only [List.prod_cons,List.prod_nil,mul_one,commutatorElement_def,
    _root_.mul_inv_rev,inv_inv,_root_.mul_assoc]

private theorem compare {T : Type} [Group T] (U : UnitaryAction T I)
    {F Ω : Finset G} {M : G → Matrix I I ℂ} {ε P : ℝ}
    (model : LocalModel Ω ε M) (pp : 0 ≤ P)
    (sub : ball F P ⊆ Ω) (fit : ball F (8*P) ⊆ Ω)
    {x y g : G} (hx : x ∈ ball F P) (hy : y ∈ ball F P) (hg : g ∈ ball F P)
    {a b k : T} (ea : U.rep a = M x) (eb : U.rep b = M y) (ek : U.rep k = M g) :
    (M ⁅x,g*y*g⁻¹⁆ - U.rep ⁅a,k*b*k⁻¹⁆).opNorm ≤ 7*ε := by
  have letters : ∀ z ∈ [x,g,y,g⁻¹,x⁻¹,g,y⁻¹,g⁻¹], z ∈ ball F P := by
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,
      and_true,hx,hy,hg,mem_ball_inv hx,mem_ball_inv hy,mem_ball_inv hg]
  have len : [x,g,y,g⁻¹,x⁻¹,g,y⁻¹,g⁻¹].length = 8 := rfl
  have err := model.ball_error (wordBalls F) pp [x,g,y,g⁻¹,x⁻¹,g,y⁻¹,g⁻¹] letters
    (by rw [len,Nat.cast_ofNat]; exact fit)
  rw [← expansion x y g,← expansion a b k,map_list_prod]
  simp only [List.map_cons,List.map_nil,U.rep_inv,ea,eb,ek,
    model.adjoint _ (sub hx),model.adjoint _ (sub hy),model.adjoint _ (sub hg)] at err ⊢
  rw [len,show 8 - 1 = (7:ℕ) from rfl,Nat.cast_ofNat] at err
  exact err

private theorem represented {T : Type} [Group T] (U : UnitaryAction T I)
    (E : Matrix I I ℂ) (x : T) :
    U.defect E x 1 = ((1-U.rep x)*E).opNorm := by
  rw [UnitaryAction.defect,UnitaryAction.shift,one_smul,← opNorm_eq_norm,
    Matrix.sub_mul,opNorm_sub_comm,Matrix.sub_mul]

private theorem leak {T : Type} [Group T] (U : UnitaryAction T I)
    (E : Matrix I I ℂ) (x : T) :
    U.leak E x = (E*U.rep x-U.rep x*E).opNorm := by
  rw [UnitaryAction.leak,← opNorm_eq_norm,opNorm_sub_comm]

theorem merge {F Ω : Finset G} {M : G → Matrix I I ℂ} {ε P L : ℝ}
    (model : LocalModel Ω ε M) (pp : 0 ≤ P)
    (sub : ball F P ⊆ Ω) (fit : ball F (8*P) ⊆ Ω)
    (proj : IsStarProjection E) (le : ∀ z ∈ ball F P, (E*M z-M z*E).opNorm ≤ L)
    {x y g : G} (hx : x ∈ ball F P) (hy : y ∈ ball F P) (hg : g ∈ ball F P) :
    ((1-M ⁅x,g*y*g⁻¹⁆)*E).opNorm ≤
      2*((1-M x)*E).opNorm*((1-M y)*E).opNorm + 24*L + 7*ε := by
  let U : UnitaryAction (unitaryGroup I ℂ) I :=
    ⟨(unitaryGroup I ℂ).subtype,fun u => u.property⟩
  let a : unitaryGroup I ℂ := ⟨M x,model.unitary _ (sub hx)⟩
  let b : unitaryGroup I ℂ := ⟨M y,model.unitary _ (sub hy)⟩
  let k : unitaryGroup I ℂ := ⟨M g,model.unitary _ (sub hg)⟩
  have err := compare U model pp sub fit hx hy hg
    (show U.rep a = M x from rfl) (show U.rep b = M y from rfl) (show U.rep k = M g from rfl)
  have step := U.motion_merge E a b k 1 1 proj.isIdempotentElem
    (by rw [← opNorm_eq_norm]; exact proj.opNorm_le_one) norm_one norm_one (L:=L)
    (by rw [leak]; exact le _ hx) (by rw [leak]; exact le _ hy) (by rw [leak]; exact le _ hg)
  rw [UnitaryAction.motion,represented,represented,represented] at step
  rw [Matrix.sub_mul,Matrix.one_mul] at step ⊢
  apply (opNorm_sub_le_add_sub _ (U.rep ⁅a,k*b*k⁻¹⁆ * E) _).trans
  apply add_le_add step
  rw [opNorm_sub_comm,← Matrix.sub_mul]
  exact (opNorm_mul_le_left _ proj.opNorm_le_one).trans err

end BabaiDiameter.LogLog.RootWord
