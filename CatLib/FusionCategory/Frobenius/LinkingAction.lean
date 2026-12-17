/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:12:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinkingPoint
public import CatLib.TwoCategory.Modules.Decomposition
public import CatLib.TwoCategory.Modules.Regular
public import CatLib.TwoCategory.Modules.Semisimple
public import CatLib.FusionCategory.Morita.NonzeroProduct
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator

/-! # The regular action and an arbitrary indecomposable summand -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Linking
open CategoryTheory MonoidalCategory Limits
open Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096


open TwoCategory TwoCategory.ModCat MonoidalLeftAction
open scoped MonoidalLeftAction

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]

abbrev Modules (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] := ModCat.{0,1} ℂ C

def point (D : Bool → Modules C) (b : Bool) : Point (D b) (sum D) where
  i := inclusion D b
  p := projection D b
  a := inclusionAdjunction D b
  unitIso := (inclusionProjection D b).isIso_inv

/-- Composition of the orbit functor with right translation is the orbit
functor of the translate. Inspect only the component at the tensor unit. -/
def action (N : Modules C) (X : C) (m : N) :
    (regularHom N).inverse.obj (X ⊙ₗ m) ≅
      (regularEnd ℂ C).functor.obj X ≫ (regularHom N).inverse.obj m := by
  let H := regularHom N
  let F : C ⥤ N.carrier := (H.inverse.obj m).obj.toFunctor
  apply H.fullyFaithfulFunctor.preimageIso
  refine H.counitIso.app _ ≪≫ (actionLeft N X).mapIso (H.counitIso.app m).symm ≪≫ ?_
  change X ⊙ₗ F.obj (𝟙_ C) ≅ F.obj (𝟙_ C ⊗ X)
  exact Functor.LeftLinear.μₗIso F X (𝟙_ C) ≪≫ F.mapIso ((ρ_ X) ≪≫ (λ_ X).symm)

variable {M : Type 1} [Category.{0} M] [Abelian M] [Linear ℂ M]
    [FiniteAbelianCategory ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m)

omit [Linear ℂ M] [FiniteAbelianCategory ℂ M] [LinearModuleCategory C M ℂ] in
include irr ss in
theorem indecomposable : IsIndecomposableModuleCategory ℂ C M := by
  apply indecomposable_of_translate_hom
  intro m n hm hn
  obtain ⟨Y,s,i,mi⟩ := (ss n).hasFiniteLength.exists_simple_mono hn
  obtain ⟨X,p,hp⟩ := irr.exists_translate_epi_of_not_isZero ss hm (SimpleClass.of Y)
  let f := p ≫ (SimpleClass.repOfIso Y).hom
  refine ⟨X,f ≫ i,fun h => Simple.not_isZero Y (IsZero.of_epi_eq_zero f ?_)⟩
  exact (cancel_mono i).mp (by rw [h,zero_comp])

include irr in
theorem simple [Nonempty (SimpleClass M)] : SimpleObject (ModCat.of ℂ C M ss) := by
  let : Nonempty (SimpleClass (ModCat.of ℂ C M ss).carrier) := inferInstanceAs (Nonempty (SimpleClass M))
  exact simple_of_indecomposable _ (indecomposable irr ss)

end CatLib.Frobenius.Linking
