/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:07:53 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.BraidedModules
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Tensor product of modules over a braided commutative algebra

The bimodules satisfying `λ = ρ ∘ c` are closed under the relative tensor
product. Transport along the forgetful equivalence gives the usual tensor on
right modules, with regular module as unit (DMNO, §3.2).
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
variable (A : Mon C)

/-- The bimodules whose left action is determined by their right action via `λ = ρ ∘ c`. -/
def inducedLeft : ObjectProperty (Bimod A A) :=
  fun P => P.actLeft = (β_ A.X P.X).hom ≫ P.actRight

/-- Forget the induced left action to recover an ordinary right module. -/
def forgetInducedLeft : (inducedLeft A).FullSubcategory ⥤ RightModules A.X where
  obj P := ofAction { act := P.obj.actRight, unit := P.obj.actRight_one, assoc := P.obj.right_assoc }
  map f := { f := f.hom.hom, h := f.hom.right_act_hom.symm }

variable [IsCommMonObj A.X]

/-- Equivalence between right modules and bimodules satisfying `λ = ρ ∘ c`. -/
def inducedLeftEquivalence : (inducedLeft A).FullSubcategory ≌ RightModules A.X :=
  CategoryTheory.Equivalence.mk' (forgetInducedLeft A)
    (ObjectProperty.lift _ (toBraidedBimod A) (fun _ => rfl))
    (NatIso.ofComponents (fun P => (inducedLeft A).isoMk (Bimod.isoOfIso (Iso.refl P.obj.X)
      (by simpa [inducedLeft, forgetInducedLeft, toBraidedBimod, braidedBimodule, ofAction, action,
            RightModuleObject.braidedLeftAction] using P.property)
      (by simp [forgetInducedLeft, toBraidedBimod, braidedBimodule, ofAction])))
      (by intro P Q f; apply ObjectProperty.hom_ext; apply Bimod.hom_ext
          exact (Category.comp_id f.hom.hom).trans (Category.id_comp f.hom.hom).symm))
    (NatIso.ofComponents (fun M => Monad.Algebra.isoMk (Iso.refl M.A) (by simp [forgetInducedLeft,
      toBraidedBimod, braidedBimodule, ofAction]))
      (by intro M N f; ext; exact (Category.comp_id _).trans (Category.id_comp _).symm))

    (fun P => Monad.Algebra.Hom.ext (Category.id_comp (𝟙 P.obj.X)))

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

instance : (inducedLeft A).IsMonoidal where
  prop_unit := (IsCommMonObj.mul_comm A.X).symm
  prop_tensor P Q hP hQ := by
    change P.actLeft = _ at hP
    change Q.actLeft = _ at hQ
    change Bimod.TensorBimod.actLeft P Q =
      (β_ A.X (Bimod.TensorBimod.X P Q)).hom ≫ Bimod.TensorBimod.actRight P Q
    let p : P.X ⊗ Q.X ⟶ Bimod.TensorBimod.X P Q :=
      coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)
    apply (cancel_epi ((tensorLeft A.X).map p)).mp
    change A.X ◁ p ≫ _ = A.X ◁ p ≫ _
    rw [Bimod.TensorBimod.whiskerLeft_π_actLeft, braiding_naturality_right_assoc,
      Bimod.TensorBimod.π_tensor_id_actRight, braiding_tensor_right_hom, hP]
    simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
    have bal : P.actRight ▷ Q.X ≫ p = ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft) ≫ p :=
      coequalizer.condition _ _
    simpa only [Category.assoc, hQ, whiskerLeft_comp] using
      (congrArg (fun f => (α_ A.X P.X Q.X).inv ≫ (β_ A.X P.X).hom ▷ Q.X ≫ f) bal)

/-- The tensor product in `C_A` is `M ⊗_A N`, with the algebra acting on the right of `N`.
Its tensor unit is the regular right module `(A, μ)`. -/
instance monoidal {R : C} [MonObj R] [IsCommMonObj R] : MonoidalCategory (RightModules R) :=
  Monoidal.transport (inducedLeftEquivalence (Mon.mk R))

/-- The underlying carrier of the tensor unit of `C_A` is `A`. -/
@[simp] theorem unit_carrier : (𝟙_ (RightModules A.X)).A = A.X := rfl

/-- The action on the tensor unit of `C_A` is the multiplication `μ : A ⊗ A ⟶ A`. -/
@[simp] theorem unit_action : (𝟙_ (RightModules A.X)).a = μ[A.X] := rfl

end CatLib.RightModules
