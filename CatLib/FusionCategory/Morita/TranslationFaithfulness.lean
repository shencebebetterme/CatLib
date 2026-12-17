/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:26:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.TranslationDescent
public import CatLib.TensorCategory.Module.BalancedLeftAction
public import CatLib.FusionCategory.Morita.InvertibleClasses

/-!
# Full faithfulness of translations on invertible bimodules

For inverse bimodule categories `M,N`, the relative product `N ⊠_C M ≃ D`
turns each module transformation `R_X ⟶ R_Y` on `M` into one on the
regular module `D`. The latter is right translation by a unique map
`f : X ⟶ Y`. A slice of the opposite product containing `𝟙_ C` as a
retract gives a faithful test on `M`, so the original transformation
was already translation by `f`.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Proposition 4.2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalRightAction Limits
open Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u

namespace BimoduleTensorProduct
variable {k : Type*} [Field k] {C M N : Type*} {D : Type (u+1)}
    [Category* C] [Category* M] [Category* N] [Category.{u} D]
    [MonoidalCategory C] [FusionCategory k D]
    [MonoidalLeftAction D N] [MonoidalRightAction C N] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory D C N] [b : BimoduleCategory C D M]
    [Abelian N] [Abelian M] [Linear k N] [Linear k M]
    (T : BimoduleTensorProduct.{u,u+1} k D C D N M D)

local notation "U" => T.tensor.obj
local notation "R" => b.rightTranslations

/-- A map acting by right translation on `M` acts by right translation on pure tensors. -/
theorem translateApp_map {X Y : D} (f : X ⟶ Y) (n : N) (m : M) :
    T.outer.translateApp ((R).map f) n m = (U).toFunctor.obj (n,m) ◁ f := by
  let := T.outer.rightLinear n
  apply (cancel_mono (T.outer.rightIso n m Y).hom).mp
  rw [T.outer.translateApp_right]
  exact (μᵣ_naturality_right ((U).second n) m f).symm

include T in
/-- If the left inverse pairing `N ⊠_C M ≃ D` exists, `D` acts faithfully on `M`. -/
theorem faithful_rightTranslations : (R).Faithful := by
  constructor
  intro X Y f g h
  let s := ModuleFunctor.regularAction D D
  let : s.IsEquivalence := (ModuleFunctor.regularEquivalence D D).isEquivalence_inverse
  apply s.map_injective
  apply ModuleFunctor.Hom.ext
  let (Z : D) : PreservesFiniteColimits (actionRight D Z) := inferInstanceAs
    (PreservesFiniteColimits (tensorRight Z))
  let (Z : D) : (actionRight D Z).Linear k := inferInstanceAs ((tensorRight Z).Linear k)
  change (show actionRight D X ⟶ actionRight D Y from (s.map f).hom) = (s.map g).hom
  apply T.toRelativeDeligneTensorProduct.natTrans_ext
  intro n m
  exact (T.translateApp_map f n m).symm.trans
    ((congrArg (fun a => T.outer.translateApp a n m) h).trans (T.translateApp_map g n m))

/-- If `n ⊠ −` is faithful for one `n`, every module transformation on `M`
between right translations comes from an actual morphism of `D`. -/
theorem full_rightTranslations (n : N) (faithful : ((U).second n).Faithful) : (R).Full := by
  let (Z : D) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft D Z) :=
    inferInstanceAs (PreservesFiniteColimits (tensorLeft Z))
  let (Z : D) : (MonoidalLeftAction.actionLeft D Z).Linear k :=
    inferInstanceAs ((tensorLeft Z).Linear k)
  let (Z : D) : PreservesFiniteColimits (actionRight D Z) :=
    inferInstanceAs (PreservesFiniteColimits (tensorRight Z))
  let (Z : D) : (actionRight D Z).Linear k := inferInstanceAs ((tensorRight Z).Linear k)
  constructor
  intro X Y a
  obtain ⟨t, h⟩ := T.exists_translation a
  let s := ModuleFunctor.regularAction D D
  let : s.IsEquivalence := (ModuleFunctor.regularEquivalence D D).isEquivalence_inverse
  obtain ⟨f,hf⟩ := s.map_surjective (show s.obj X ⟶ s.obj Y from t)
  refine ⟨f, ModuleFunctor.Hom.ext (NatTrans.ext (funext fun m => ?_))⟩
  apply ((U).second n).map_injective
  apply (cancel_epi (T.outer.rightIso n m X).hom).mp
  have eq : (U).toFunctor.obj (n,m) ◁ f = T.outer.translateApp a n m := by
    exact (congrArg (fun z : s.obj X ⟶ s.obj Y => z.hom.app ((U).toFunctor.obj (n,m))) hf).trans
      (h n m)
  rw [← T.outer.translateApp_right, T.translateApp_map, eq, T.outer.translateApp_right]

end BimoduleTensorProduct

namespace InverseBimoduleCategories
variable {k : Type u} [Field k] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D C}
    (p : InverseBimoduleCategories.{u,u+1} k C D M.carrier N.carrier)

/-- The inverse pairing admits a faithful slice `n ⊠ − : M ⥤ D`. -/
theorem exists_faithful_second :
    ∃ n, (p.right.tensor.obj.second n).Faithful := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  obtain ⟨m,n,⟨r⟩⟩ := p.left.toRelativeDeligneTensorProduct.exists_retract_simple_of_semisimple
    (IsMultifusionCategory.semisimple (k := k)) (𝟙_ C)
  let := p.left.outer.rightLinear m
  exact ⟨n, p.right.toRelativeDeligneTensorProduct.faithful_second_of_retract
    M.leftAt M.leftBy (p.left.tensor.obj.second m) (p.left.tensor.property.2 m) n r⟩

include p in
/-- Both inverse pairings imply that `D → Fun_C(M,M)`, `X ↦ (− · X)` is fully faithful.
This holds in arbitrary characteristic. -/
def fullyFaithful_rightTranslations : M.bimodule.rightTranslations.FullyFaithful := by
  let := p.right.faithful_rightTranslations
  let := p.right.full_rightTranslations _ (Classical.choose_spec p.exists_faithful_second)
  exact Functor.FullyFaithful.ofFullyFaithful _

end InverseBimoduleCategories
end CatLib
