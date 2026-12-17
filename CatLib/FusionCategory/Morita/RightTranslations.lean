/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:28:33 +08:00
-/
module

public import CatLib.FusionCategory.Morita.TranslationFaithfulness
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import CatLib.FusionCategory.MoritaWitness

/-!
# The right action in the dual category

The interchange on a finite semisimple bimodule category `M` gives a
linear tensor functor `Dᴹᵒᵖ ⥤ Fun_C(M,M)`. For an inverse pair, its
full faithfulness implies `End(Id_M) ≃ k`. In particular the action
of `C` on `M` is nonzero and indecomposable.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Proposition 4.2 and Corollary 4.4.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
universe u

namespace FiniteSemisimpleBimoduleCategory
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k C D)

private theorem additive_of_rightExact {P Q : Type*} [Category* P] [Category* Q] [Abelian P] [Abelian Q]
    (F : P ⥤ Q) (h : PreservesFiniteColimits F) : F.Additive := by
  let := Abelian.hasFiniteBiproducts (C := P)
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact F.additive_of_preservesBinaryBiproducts

/-- A separately right-exact bilinear action is exact in the fusion variable. -/
theorem linearModule : LinearModuleCategory C M.carrier k := by
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let (m : M.carrier) : (actionRight C m).Additive :=
    additive_of_rightExact (actionRight C m) (M.leftAt m).1
  exact {
    additive_left X := additive_of_rightExact (actionLeft M.carrier X) (M.leftBy X).1
    linear_left X := (M.leftBy X).2
    linear_right m := (M.leftAt m).2
    leftExact_right m := (exact_of_all_projective _).1
    rightExact_right m := (M.leftAt m).1 }

attribute [local instance] endofunctorMonoidalCategory linearModule

/-- Right translation `R_X(m) = m · X` with its given left lineator. -/
def exactTranslations : D ⥤ RightExactModuleFunctor C M.carrier M.carrier k :=
  (rightExactModuleFunctor C M.carrier M.carrier k).lift M.bimodule.rightTranslations M.rightBy

instance : M.exactTranslations.Monoidal :=
  monoidalLift (rightExactModuleFunctor C M.carrier M.carrier k) M.bimodule.rightTranslations M.rightBy

/-- The right action as a tensor functor `Dᴹᵒᵖ ⥤ C*_M`. The tensorator uses
the original action associator `(m · Y) · X ≅ m · (Y ⊗ X)`. -/
def rightActionDual : Dᴹᵒᵖ ⥤ DualModuleCategory C M.carrier k :=
  reversedFunctor M.exactTranslations

instance : M.rightActionDual.Monoidal := inferInstanceAs (reversedFunctor M.exactTranslations).Monoidal

instance : M.rightActionDual.Additive where
  map_add {X Y f g} := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let F := MonoidalRightAction.actionLeft D m
    let : PreservesFiniteColimits F := (M.rightAt m).1
    let := Abelian.hasFiniteBiproducts (C := D)
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
    let := F.additive_of_preservesBinaryBiproducts
    exact F.map_add (f := f.unmop) (g := g.unmop)

instance : M.rightActionDual.Linear k where
  map_smul {X Y} f r := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let F := MonoidalRightAction.actionLeft D m
    let : F.Linear k := (M.rightAt m).2
    exact F.map_smul r f.unmop

/-- Full faithfulness is unchanged by corestriction and reversing both tensor orders. -/
def fullyFaithful_rightActionDual (ff : M.bimodule.rightTranslations.FullyFaithful) :
    M.rightActionDual.FullyFaithful where
  preimage a := (ff.preimage a.unmop.hom).mop
  map_preimage _ := Quiver.Hom.unmop_inj (ObjectProperty.hom_ext _ (ff.map_preimage _))
  preimage_map f := Quiver.Hom.unmop_inj (ff.preimage_map f.unmop)

end FiniteSemisimpleBimoduleCategory

namespace InverseBimoduleCategories
variable {k : Type u} [Field k] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D C}
    (p : InverseBimoduleCategories.{u,u+1} k C D M.carrier N.carrier)

attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule
include p

/-- The actual tensor functor of the right action is fully faithful. -/
def fullyFaithful_dual : M.rightActionDual.FullyFaithful :=
  M.fullyFaithful_rightActionDual p.fullyFaithful_rightTranslations

/-- A two-sided inverse implies that every module endomorphism of `Id_M` is scalar. -/
theorem dualUnitScalars :
    Function.Bijective (algebraMap k (End (𝟙_ (DualModuleCategory C M.carrier k)))) := by
  let := FusionCategory.reverseTensor (C := D) (k := k)
  have h := (bijective_algebraMap_end_map_iff k M.rightActionDual p.fullyFaithful_dual
    (𝟙_ Dᴹᵒᵖ)).mpr (IsTensorCategory.unit_scalars (k := k))
  exact bijective_algebraMap_end_of_iso (Functor.Monoidal.εIso M.rightActionDual).symm h

/-- The simple classes of an invertible bimodule category form one left orbit. -/
theorem indecomposable :
    IsIndecomposableSemisimpleAction (C := C) (M := M.carrier) :=
  indecomposable_of_dualUnitScalars M.semisimple k p.dualUnitScalars.surjective

/-- The category underlying an inverse bimodule has at least one simple object. -/
theorem nonempty_simples : Nonempty (SimpleClass M.carrier) := by
  by_contra empty
  have sub (m : M.carrier) : 𝟙 m = 0 :=
    Semisimple.map_ext_simple (𝟭 M.carrier) (M.semisimple m) (fun i _ => (empty ⟨i⟩).elim)
  apply zero_ne_one (α := k)
  apply p.dualUnitScalars.injective
  rw [map_zero, map_one]
  apply End.ext
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact (sub m).symm

end InverseBimoduleCategories
end CatLib
