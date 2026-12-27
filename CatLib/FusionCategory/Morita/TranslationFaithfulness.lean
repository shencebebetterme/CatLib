/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:26:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.TranslationFaithfulness
public import CatLib.FusionCategory.Morita.InvertibleClasses

/-!
# Full faithfulness of translations on invertible bimodules

For inverse bimodule categories `M,N`, the relative product `N ⊠_C M ≃ D`
turns each module transformation `R_X ⟶ R_Y` on `M` into one on the
regular module `D`. The latter is right translation by a unique map
`f : X ⟶ Y`. A nonzero pure tensor in the opposite product gives a faithful
slice on `M`, so the original transformation was already translation by `f`.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Proposition 4.2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u z

namespace FiniteSemisimpleBimoduleCategory
open MonoidalLeftAction
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k C D)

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

end FiniteSemisimpleBimoduleCategory

namespace InverseBimoduleCategories
variable {k : Type u} [Field k] {C D : Type z} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{z,u} k D C}
    (p : InverseBimoduleCategories.{u,z} k C D M.carrier N.carrier)

/-- The inverse pairing admits a faithful slice `n ⊠ − : M ⥤ D`. -/
theorem exists_faithful_second :
    ∃ n, (p.right.tensor.obj.second n).Faithful := by
  let := M.linearModule
  obtain ⟨m,n,h⟩ := p.nonzero_pair
  exact ⟨n,p.faithful_slice h⟩

include p in
/-- Both inverse pairings imply that `D → Fun_C(M,M)`, `X ↦ (− · X)` is fully faithful.
This holds in arbitrary characteristic. -/
def fullyFaithful_rightTranslations : M.bimodule.rightTranslations.FullyFaithful := by
  let := M.linearModule
  obtain ⟨_,_⟩ := p.translations_fully_faithful
  exact Functor.FullyFaithful.ofFullyFaithful _

end InverseBimoduleCategories
end CatLib
