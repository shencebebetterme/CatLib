/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.OrderTwoTwist
public import CatLib.FusionCategory.Sphericalization.CentralSign
public import CatLib.FusionCategory.Center.InductionProjectionFormula

/-! # Tensoring the induced-unit sector by the sign

The central sign permutes simple classes. It reverses their dimensions and
preserves their squared twists. Its action pairs the multiplicities of the
induced unit and of the induced negative unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

section Permutation
variable {D : Type*} [Category* D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory ℂ D] (A : D) (e : A ⊗ A ≅ 𝟙_ D)

/-- Simple class obtained by tensoring with the chosen order-two object. -/
def tensorSimple (i : SimpleClass D) : SimpleClass D := by
  let : (tensorLeft A).IsEquivalence := (tensorLeftEquivalenceOfInverse e e).isEquivalence_functor
  let : Simple (A ⊗ i.rep) := simple_obj (tensorLeft A) i.rep
  exact SimpleClass.of (A ⊗ i.rep)

/-- Tensoring by a self-inverse object permutes simples involutively. -/
def tensorSimplePerm : Equiv.Perm (SimpleClass D) := by
  let F := tensorLeft A
  let : F.IsEquivalence := (tensorLeftEquivalenceOfInverse e e).isEquivalence_functor
  have inv : Function.Involutive (tensorSimple A e) := by
    intro i
    let : Simple (A ⊗ i.rep) := simple_obj F i.rep
    let j := tensorSimple A e i
    let : Simple (A ⊗ j.rep) := simple_obj F j.rep
    let iso : A ⊗ j.rep ≅ i.rep := whiskerLeftIso A (SimpleClass.repOfIso (A ⊗ i.rep)) ≪≫
      (α_ A A i.rep).symm ≪≫ whiskerRightIso e i.rep ≪≫ λ_ i.rep
    exact (SimpleClass.of_eq_iff.mpr ⟨iso⟩).trans (SimpleClass.of_rep i)
  exact ⟨tensorSimple A e, tensorSimple A e, inv, inv⟩

/-- A representative of the translated class is the tensor product up to isomorphism. -/
def tensorSimplePermRep (i : SimpleClass D) : (tensorSimplePerm A e i).rep ≅ A ⊗ i.rep := by
  let : (tensorLeft A).IsEquivalence := (tensorLeftEquivalenceOfInverse e e).isEquivalence_functor
  let : Simple (A ⊗ i.rep) := simple_obj (tensorLeft A) i.rep
  exact SimpleClass.repOfIso (A ⊗ i.rep)

/-- Tensor equivalence preserves the multiplicity of every simple. -/
theorem tensorSimplePerm_multiplicity (i : SimpleClass D) (Z : D) :
    Module.finrank ℂ ((tensorSimplePerm A e i).rep ⟶ A ⊗ Z) = Module.finrank ℂ (i.rep ⟶ Z) := by
  let F := tensorLeft A
  let : F.IsEquivalence := (tensorLeftEquivalenceOfInverse e e).isEquivalence_functor
  let q : (i.rep ⟶ Z) ≃ₗ[ℂ] (F.obj i.rep ⟶ F.obj Z) :=
    LinearEquiv.ofBijective (F.mapLinearMap ℂ) ⟨F.map_injective, F.map_surjective⟩
  exact (Linear.homCongr ℂ (tensorSimplePermRep A e i) (Iso.refl (A ⊗ Z))).finrank_eq.trans q.finrank_eq.symm

end Permutation

namespace SelfDualSphericalization
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion centerRigid
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] (sd : SelfDualSimples C)

/-- The central sign centralizes itself because both unitors on the unit agree. -/
theorem centralSign_self : (doubleBraiding (centralSign sd) (centralSign sd)).hom = 𝟙 _ := by
  apply Center.ext
  apply Subtype.ext
  change ((λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv) ≫ ((λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv) = 𝟙 _
  monoidal

variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]

/-- The projection formula identifies the induction of the negative unit
with the sign translate of the induction of the unit. -/
def signInductionIso : centralInductionObj ℂ (signObject sd) ≅
    centralSign sd ⊗ centralInductionObj ℂ (𝟙_ (Cover sd)) :=
  (inductionAdjunction (C := Cover sd) ℂ).1.mapIso (ρ_ (signObject sd)).symm ≪≫
    centralInduction_projection ℂ (centralSign sd) (𝟙_ (Cover sd))

omit [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))] in
/-- The spherical dimensions of paired central simples are opposites. -/
theorem centralSignPerm_dimension (b : SimpleClass (Center (Cover sd))) :
    let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
    pivotalDimension ℂ (coverPivotal sd) (q b).rep.1 = -pivotalDimension ℂ (coverPivotal sd) b.rep.1 := by
  intro q
  let p := coverPivotal sd
  let iso := (Center.forget (Cover sd)).mapIso (tensorSimplePermRep (centralSign sd) (centralSign_square sd) b)
  have eq := congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover sd)).symm (pivotalDimension_iso p iso)
  change pivotalDimension ℂ p (q b).rep.1 = pivotalDimension ℂ p (signObject sd ⊗ b.rep.1) at eq
  rw [eq, pivotalDimension_tensor, signObject_dimension, neg_one_mul]

omit [Fintype (SimpleClass (Cover sd))] in
/-- The sign permutation preserves every squared twist in the center. -/
theorem centralSignPerm_twist (r : RibbonStructure (Center (Cover sd))) (b : SimpleClass (Center (Cover sd))) :
    let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
    twistScalar ℂ r (q b)^2 = twistScalar ℂ r b^2 := by
  let E := centralSign sd
  let e := centralSign_square sd
  let : (tensorLeft E).IsEquivalence := (tensorLeftEquivalenceOfInverse e e).isEquivalence_functor
  let : Simple (𝟙_ (Center (Cover sd))) := FusionCategory.simpleUnit ℂ
  let : Simple (E ⊗ 𝟙_ (Center (Cover sd))) := simple_obj (tensorLeft E) (𝟙_ _)
  let : Simple E := Simple.of_iso (ρ_ E).symm
  let : Simple (E ⊗ b.rep) := simple_obj (tensorLeft E) b.rep
  change twistScalar ℂ r (SimpleClass.of (E ⊗ b.rep)) ^ 2 = twistScalar ℂ r b ^ 2
  simpa only [SimpleClass.of_rep] using twistSquare_tensor_orderTwo r E b.rep e (centralSign_self sd)

/-- The multiplicity of a simple in the induced unit equals that of its
sign translate in the induced sign. -/
theorem centralSignPerm_multiplicity (b : SimpleClass (Center (Cover sd))) :
    let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
    Module.finrank ℂ ((q b).rep ⟶ centralInductionObj ℂ (signObject sd)) =
      Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ (Cover sd))) := by
  intro q
  exact (Linear.homCongr ℂ (Iso.refl _) (signInductionIso sd)).finrank_eq.trans
    (tensorSimplePerm_multiplicity (centralSign sd) (centralSign_square sd) b _)

end SelfDualSphericalization
end CatLib
