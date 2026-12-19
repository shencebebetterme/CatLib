/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:02:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraExtension
public import CatLib.TensorCategory.Module.BimoduleComposition

/-! # Associativity and generators for the balanced tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory Limits MonObj Category tensorByBimodule
open scoped MonoidalLeftAction
attribute [local instance] Bimod.monBicategory
set_option maxHeartbeats 600000
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    {A : Mon C}
set_option backward.isDefEq.respectTransparency false

@[reassoc] theorem projection_assoc (P Q R : Bimod A A) :
    tensorProjection P Q ▷ R.X ≫ tensorProjection (P ⊗ Q) R ≫ (α_ P Q R).hom.hom =
      (α_ P.X Q.X R.X).hom ≫ P.X ◁ tensorProjection Q R ≫ tensorProjection P (Q ⊗ R) :=
  π_compositionApp Q R (right P)

@[reassoc] theorem projection_whiskerRight {P Q : Bimod A A} (f : P ⟶ Q) (R : Bimod A A) :
    tensorProjection P R ≫ (f ▷ R).hom = f.hom ▷ R.X ≫ tensorProjection Q R := by
  have h := tensorProjection_natural f (𝟙 R)
  rw [tensorHom_id] at h
  change _ = (f.hom ⊗ₘ 𝟙 R.X) ≫ _ at h
  rwa [tensorHom_id] at h

@[reassoc] theorem projection_whiskerLeft (R : Bimod A A) {P Q : Bimod A A} (f : P ⟶ Q) :
    tensorProjection R P ≫ (R ◁ f).hom = R.X ◁ f.hom ≫ tensorProjection R Q := by
  have h := tensorProjection_natural (𝟙 R) f
  rw [id_tensorHom] at h
  change _ = (𝟙 R.X ⊗ₘ f.hom) ≫ _ at h
  rwa [id_tensorHom] at h

theorem projection_triple {k : Type*} [Field k] [Preadditive C] [Linear k C]
    {P Q R S T U : Bimod A A} (a : P ⊗ Q ⟶ S) (b : Q ⊗ R ⟶ T)
    (c : S ⊗ R ⟶ U) (d : P ⊗ T ⟶ U) (r : k)
    (e : (α_ P Q R).hom.hom ≫ (P ◁ b).hom ≫ d.hom = r • ((a ▷ R).hom ≫ c.hom)) :
    (α_ P.X Q.X R.X).hom ≫ P.X ◁ (tensorProjection Q R ≫ b.hom) ≫
        tensorProjection P T ≫ d.hom =
      r • ((tensorProjection P Q ≫ a.hom) ▷ R.X ≫ tensorProjection S R ≫ c.hom) := by
  rw [whiskerLeft_comp,assoc (P.X ◁ _),← projection_whiskerLeft_assoc,
    ← projection_assoc_assoc,e,Linear.comp_smul,Linear.comp_smul,
    projection_whiskerRight_assoc,comp_whiskerRight,assoc]

/-- The projection on a free generator computes the canonical
isomorphism (X ⊗ A) ⊗_A Q ≅ X ⊗ Q in the reverse direction. -/
theorem projection_generator (X : C) (Q : Bimod A A) :
    (rightModuleMonad A.X).η.app X ▷ Q.X ≫ π Q ((rightModuleMonad A.X).free.obj X) =
      X ◁ (Bimod.leftUnitorBimod Q).inv.hom ≫
        (underlyingLineator Q (RightModules.regular A.X) X).hom := by
  let M := RightModules.regular A.X
  change ((ρ_ X).inv ≫ X ◁ η[A.X]) ▷ Q.X ≫ π Q (X ⊙ₗ M) =
    X ◁ ((λ_ Q.X).inv ≫ η[A.X] ▷ Q.X ≫ π Q M) ≫ (underlyingLineator Q M X).hom
  rw [whiskerLeft_comp,whiskerLeft_comp,assoc,assoc,π_lineator]
  change _ = _ ≫ _ ≫ (α_ X A.X Q.X).inv ≫ _
  rw [associator_inv_naturality_middle_assoc,comp_whiskerRight,assoc]
  monoidal


/-- Tensoring a chosen free generator with a second bimodule
identifies the ordinary and balanced products. -/
theorem projection_of_free {X : C} {P : Bimod A A} (Q : Bimod A A)
    (f : (rightModuleMonad A.X).free.obj X ≅ right P) :
    IsIso (((rightModuleMonad A.X).η.app X ≫ f.hom.f) ▷ Q.X ≫ tensorProjection P Q) := by
  let e := (Bimod.forget A (B := A)).mapIso (Bimod.leftUnitorBimod Q)
  let i := whiskerLeftIso X e.symm ≪≫ underlyingLineator Q (RightModules.regular A.X) X ≪≫
    (rightModuleMonad A.X).forget.mapIso ((tensorByBimodule Q).mapIso f)
  rw [comp_whiskerRight,assoc]
  change IsIso (_ ≫ f.hom.f ▷ Q.X ≫ π Q (right P))
  rw [← π_map,← assoc,projection_generator,assoc]
  exact show IsIso i.hom from inferInstance

end CatLib.Bimodule
