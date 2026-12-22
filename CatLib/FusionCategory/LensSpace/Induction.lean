/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:31:56 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherIndicator
public import CatLib.FusionCategory.Center.RelativeInductionWeight

/-! # Central surgery and weighted cyclic rotations -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]
    [Fintype (SimpleClass (Center C))] (p : PivotalStructure C)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)

def volume : ℂ := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2

def numerator (j : ℕ) : ℂ := ∑ i : SimpleClass (Center C),
  ribbonTrace ℂ r i.rep (𝟙 _) ^ 2 * (twistScalar ℂ r i)⁻¹ ^ j

/-- The inverse cyclic moment in positive degree, extended by the dimension at zero. -/
def moment (V : C) : ℕ → ℂ
  | 0 => pivotalDimension ℂ p V
  | n+1 => inverseRotationIndicator p (Vᘁ : C) n

omit [Fintype (SimpleClass C)] in
theorem inverse_trace (Z : Center C) (j : ℕ) :
    ribbonTrace ℂ r Z ((End.of (r.θ.inv.app Z) ^ j).asHom) =
      ∑ i : SimpleClass (Center C), (Module.finrank ℂ (i.rep ⟶ Z) : ℂ) *
        (twistScalar ℂ r i)⁻¹ ^ j * ribbonTrace ℂ r i.rep (𝟙 _) := by
  have components (Y : Center C) : ((End.of r.θ.inv ^ j).asHom).app Y =
      (End.of (r.θ.inv.app Y) ^ j).asHom := by induction j <;> simp_all [pow_succ]
  have tr := ribbonTrace_sum_simples ℂ r ((End.of r.θ.inv ^ j).asHom) Z
  simp_rw [components] at tr
  rw [tr]
  apply Finset.sum_congr rfl
  intro i _
  let z := twistScalar ℂ r i
  have nz := (twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i)).isUnit.ne_zero
  have inv : r.θ.inv.app i.rep = z⁻¹ • 𝟙 i.rep := by
    apply (cancel_mono (r.θ.hom.app i.rep)).mp
    rw [Iso.inv_hom_id_app,← twistScalar_smul_id ℂ r i,Linear.smul_comp]
    change 𝟙 i.rep = z⁻¹ • (𝟙 i.rep ≫ (z • 𝟙 i.rep))
    simp [smul_smul,show z ≠ 0 from nz]
  rw [inv]
  change _ * ribbonTrace ℂ r i.rep (((z⁻¹ • (1 : End i.rep)) ^ j).asHom) = _
  rw [smul_pow,one_pow]
  change _ * ribbonTrace ℂ r i.rep ((z⁻¹)^j • 𝟙 i.rep) = _
  rw [map_smul,smul_eq_mul,mul_assoc]

include ht

omit [Fintype (SimpleClass (Center C))] in
theorem induced (hs : p.IsSpherical) (V : C) (j : ℕ) :
    let Z := centralInductionObj ℂ V
    ribbonTrace ℂ r Z ((End.of (r.θ.inv.app Z) ^ j).asHom) = volume p * moment p V j := by
  intro Z
  cases j with
  | succ n => exact induction_inverseTwist_trace_higher p hs r ht V n
  | zero =>
    rw [pow_zero]
    change ribbonTrace ℂ r Z (𝟙 _) = _
    rw [centerDimension_eq_pivotalDimension p r ht]
    change pivotalDimension ℂ p (inductionEnd V) = _
    rw [inductionEnd,pivotalDimension_biproduct,volume,Finset.sum_mul]
    have dual (i : SimpleClass C) : pivotalDimension ℂ p (i.repᘁ : C) = pivotalDimension ℂ p i.rep :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm
    simp_rw [pivotalDimension_tensor,dual,moment]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Forgetful–induction reciprocity converts the squared dimensions of
central labels to a disk weight and the trace of a single cyclic shift. -/
theorem weighted_rotation (hs : p.IsSpherical) (j : ℕ) :
    numerator r j = volume p * ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep * moment p i.rep j := by
  let W (i : SimpleClass C) := centralInductionObj ℂ i.rep
  have dim (b : SimpleClass (Center C)) :
      ribbonTrace ℂ r b.rep (𝟙 _) = ∑ i : SimpleClass C,
        (Module.finrank ℂ (b.rep ⟶ W i) : ℂ) * pivotalDimension ℂ p i.rep := by
    rw [centerDimension_eq_pivotalDimension p r ht,pivotalDimension_sum_simples]
    apply Finset.sum_congr rfl
    intro i _
    have eq : Module.finrank ℂ (b.rep ⟶ W i) = Module.finrank ℂ (b.rep.1 ⟶ i.rep) :=
      (adjointHomLinearEquiv ℂ (inductionAdjunction (C := C) ℂ).2 b.rep i.rep).finrank_eq
    rw [eq,simple_hom_finrank_swap ℂ i.rep]
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (volume p),← induced p r ht hs, inverse_trace,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [pow_two,dim b,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CatLib.LensSpace
