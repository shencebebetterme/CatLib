/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.Signs
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # The central sign of the spherical cover

The negative lift of the unit has a canonical half-braiding. On forgetting
the lift it is the passage from the left unitor to the right unitor.
-/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] (sd : SelfDualSimples C)
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion

/-- The right action of the sign also reverses the lift, through the right unitor. -/
def tensor_signObject (A : Cover sd) : A ⊗ signObject sd ≅ opposite sd A := by
  let U := 𝟙_ (Cover sd)
  have unitor : (ρ_ A.obj).hom ≫ A.lift.1.hom =
      (A.lift.tensor (fourthDual_monoidal sd) U.lift).1.hom ≫ (doubleDual C).map (ρ_ A.obj).hom :=
    (ρ_ A).hom.2
  refine SphericalCover.isoMk (ρ_ A.obj) ?_
  change (ρ_ A.obj).hom ≫ ((-1 : ℂ) • A.lift.1.hom) =
    ((A.lift.1.hom ⊗ₘ ((-1 : ℂ) • U.lift.1.hom)) ≫ (doubleDualTensor A.obj U.obj).hom) ≫ (doubleDual C).map (ρ_ A.obj).hom
  have ht : ((A.lift.1.hom ⊗ₘ ((-1 : ℂ) • U.lift.1.hom)) ≫ (doubleDualTensor A.obj U.obj).hom) =
      (-1 : ℂ) • (A.lift.tensor (fourthDual_monoidal sd) U.lift).1.hom := by
    change _ = (-1 : ℂ) • ((A.lift.1.hom ⊗ₘ U.lift.1.hom) ≫ _)
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
  rw [ht, Linear.smul_comp, Linear.comp_smul, unitor]

/-- The sign object with its canonical central structure. -/
def centralSign : Center (Cover sd) :=
  ⟨signObject sd, {
    β := fun A => signObject_tensor sd A ≪≫ (tensor_signObject sd A).symm
    monoidal := fun A B => by
      apply Subtype.ext
      change (λ_ (A.obj ⊗ B.obj)).hom ≫ (ρ_ (A.obj ⊗ B.obj)).inv =
        (α_ _ _ _).inv ≫ (((λ_ A.obj).hom ≫ (ρ_ A.obj).inv) ▷ B.obj) ≫ (α_ _ _ _).hom ≫
          (A.obj ◁ ((λ_ B.obj).hom ≫ (ρ_ B.obj).inv)) ≫ (α_ _ _ _).inv
      monoidal
    naturality := fun {A B} f => by
      apply Subtype.ext
      change ((𝟙_ C) ◁ f.1) ≫ (λ_ B.obj).hom ≫ (ρ_ B.obj).inv =
        ((λ_ A.obj).hom ≫ (ρ_ A.obj).inv) ≫ (f.1 ▷ (𝟙_ C))
      rw [← Category.assoc, leftUnitor_naturality, Category.assoc, rightUnitor_inv_naturality f.1, Category.assoc] }⟩

/-- The central sign has order two already in the Drinfeld center. -/
def centralSign_square : centralSign sd ⊗ centralSign sd ≅ 𝟙_ (Center (Cover sd)) := by
  let e := signObject_square sd
  let f : centralSign sd ⊗ centralSign sd ⟶ 𝟙_ (Center (Cover sd)) := {
    f := e.hom
    comm := fun A => by
      apply Subtype.ext
      let u : (𝟙_ C) ⊗ (𝟙_ C) ⟶ (𝟙_ C) := (λ_ (𝟙_ C)).hom ≫ 𝟙 _
      let b : (𝟙_ C) ⊗ A.obj ⟶ A.obj ⊗ (𝟙_ C) := (λ_ A.obj).hom ≫ (ρ_ A.obj).inv
      change (u ▷ A.obj) ≫ b =
        ((α_ _ _ _).hom ≫ ((𝟙_ C) ◁ b) ≫ (α_ _ _ _).inv ≫ (b ▷ (𝟙_ C)) ≫ (α_ _ _ _).hom) ≫
          (A.obj ◁ u)
      dsimp only [u, b]
      monoidal }
  let : IsIso f.f := inferInstanceAs (IsIso e.hom)
  exact Center.isoMk f

end CatLib.SelfDualSphericalization
