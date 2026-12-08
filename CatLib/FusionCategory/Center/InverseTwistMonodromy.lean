module

public import CatLib.FusionCategory.Center.GaloisModularRows
public import CatLib.FusionCategory.Center.RibbonGenerators
public import CatLib.FusionCategory.Center.InductionProjectionFormula

/-! # The spectral expansion of the inverse-twist induction trace with a central loop -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory Matrix
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Closing the last strand preserves naturality in the first strand. -/
theorem pivotalPartialRight_naturality (p : PivotalStructure C) (W : C)
    {X Y : C} (f : X ⟶ Y) (a : X ⊗ W ⟶ X ⊗ W) (b : Y ⊗ W ⟶ Y ⊗ W)
    (slide : f ▷ W ≫ b = a ≫ f ▷ W) :
    f ≫ pivotalPartialRight p b = pivotalPartialRight p a ≫ f := by
  dsimp only [pivotalPartialRight]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc f,←whisker_exchange_assoc f (η_ W (Wᘁ : C)),
    associator_inv_naturality_left_assoc f,←comp_whiskerRight_assoc,slide,comp_whiskerRight_assoc,
    associator_naturality_left_assoc f,←whisker_exchange_assoc f (pivotalCap p W),rightUnitor_naturality]

/-- A loop of fixed central color around a moving central object is natural
in that object. -/
def monodromyLoopNat (p : PivotalStructure C) (W : Center C) : 𝟭 (Center C) ⟶ 𝟭 (Center C) where
  app Z := monodromyLoop p Z W
  naturality {X Y} f := pivotalPartialRight_naturality (centerPivotal p) W f _ _ (by simp)

section Fusion
variable [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i)^2

omit [Fintype (SimpleClass C)] in
/-- The inverse twist on a simple is multiplication by the reciprocal of its
twist scalar. -/
private theorem inverse_scalar (b : L) : r.θ.inv.app b.rep = (twistScalar ℂ r b)⁻¹ • 𝟙 b.rep := by
  apply (cancel_mono (r.θ.hom.app b.rep)).mp
  rw [Iso.inv_hom_id_app,←twistScalar_smul_id ℂ r b,Linear.smul_comp]
  simp [smul_smul,(twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b)).isUnit.ne_zero]

include ht in
/-- The m-th inverse-twist trace of induction, with arbitrary simple external
color, is the normalized Hopf matrix on the twist-weighted multiplicity vector. -/
theorem induction_inverseTwist_monodromy_spectral (i : L) (V : C) (m : ℕ) :
    let Z := centralInductionObj ℂ V
    let u := (End.of (r.θ.inv.app Z) ^ m).asHom
    ribbonTrace ℂ r Z (monodromyLoop p Z i.rep ≫ u) / D =
      (centerNormalizedS p r *ᵥ (fun j : L =>
        (twistScalar ℂ r j)⁻¹ ^ m * (Module.finrank ℂ (j.rep.1 ⟶ V) : ℂ))) i := by
  intro Z u
  let a := monodromyLoopNat p i.rep ≫ (End.of r.θ.inv ^ m).asHom
  have component (Y : Center C) : ((End.of r.θ.inv ^ m).asHom).app Y =
      (End.of (r.θ.inv.app Y) ^ m).asHom := by induction m <;> simp_all [pow_succ]
  have cut : ribbonTrace ℂ r Z (monodromyLoop p Z i.rep ≫ u) =
      ∑ j : L, (Module.finrank ℂ (j.rep ⟶ Z) : ℂ) * ribbonTrace ℂ r j.rep (a.app j.rep) := by
    convert ribbonTrace_sum_simples ℂ r a Z using 2
    exact congrArg (monodromyLoop p Z i.rep ≫ ·) (component Z).symm
  rw [cut,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have adj : Module.finrank ℂ (j.rep ⟶ Z) = Module.finrank ℂ (j.rep.1 ⟶ V) :=
    (adjointHomLinearEquiv ℂ (inductionAdjunction (C:=C) ℂ).2 j.rep V).finrank_eq
  have tr : ribbonTrace ℂ r j.rep (monodromyLoop p j.rep i.rep) = r.sMatrix ℂ i j := by
    rw [sMatrix_swap r i j,InducedUnit.sMatrix_eq_loopTrace p r ht,InductionTrace.ribbonTrace_eq_underlying p r ht]
    rfl
  have val : a.app j.rep = ((twistScalar ℂ r j)⁻¹)^m • monodromyLoop p j.rep i.rep := by
    change monodromyLoop p j.rep i.rep ≫ _ = _
    rw [component,inverse_scalar]
    change monodromyLoop p j.rep i.rep ≫ (((twistScalar ℂ r j)⁻¹ • (1 : End j.rep))^m).asHom = _
    rw [smul_pow,one_pow]
    exact (Linear.comp_smul ..).trans (congrArg (_ • ·) (Category.comp_id _))
  rw [adj,val,map_smul,smul_eq_mul,tr]
  change _ = r.sMatrix ℂ i j / D * _
  ring

end Fusion
end CatLib.FusionCenter
