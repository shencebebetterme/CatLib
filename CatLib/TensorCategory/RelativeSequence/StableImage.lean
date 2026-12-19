/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:51:08 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TranslationTransport
public import CatLib.TensorCategory.Module.FullSubcategoryAction
public import CatLib.CategoryTheory.Monoidal.Marking

/-! # Recovering a module action from a stable fully faithful image -/

@[expose] public section
noncomputable section
namespace CatLib.StableImage
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [MonoidalCategory C]
    {M N : Type*} [Category* M] [Category* N] [MonoidalLeftAction C N]
    (I : M ⥤ N) [I.Full] [I.Faithful]

/-- An objectwise condition suffices for recovering all action constraints. -/
def Stable : Prop := ∀ (X : C) (m : M), I.essImage (X ⊙ₗ I.obj m)

variable {C I} (h : Stable C I)

omit [I.Full] [I.Faithful] in
include h in
theorem closed (X : C) (n : N) (p : I.essImage n) : I.essImage (X ⊙ₗ n) :=
  Functor.essImage.ofIso ((actionLeft N X).mapIso p.getIso) (h X p.witness)

@[instance_reducible] def action : MonoidalLeftAction C M := by
  let := fullSubcategoryAction I.essImage (closed h)
  exact LinearAction.along C I.toEssImage.asEquivalence

@[instance_reducible] def inclusion : letI := action h; I.LeftLinear C := by
  let := fullSubcategoryAction I.essImage (closed h)
  let e := I.toEssImage.asEquivalence
  let := LinearAction.along C e
  let F : ModuleFunctor C M I.EssImageSubcategory :=
    { toFunctor := e.functor, linear := LinearAction.alongLinear C e }
  exact (F.comp (fullSubcategoryModuleInclusion I.essImage (closed h))).linear

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [Abelian M] [Linear k M]
  [LocallyFinite k M] [Abelian N] [Linear k N] [LinearModuleCategory C N k]
  [I.Additive] [I.Linear k]

theorem linear : letI := action h; LinearModuleCategory C M k := by
  let := action h
  let := inclusion h
  let e (m : M) : actionRight C (I.obj m) ≅ actionRight C m ⋙ I :=
    NatIso.ofComponents (fun X => μₗIso I X m) (fun f => μₗ_naturality_left I f m)
  let b (X : C) : I ⋙ actionLeft N X ≅ actionLeft M X ⋙ I :=
    NatIso.ofComponents (fun m => μₗIso I X m) (fun f => μₗ_naturality_right I X f)
  exact {
    additive_left X := by
      let := Functor.additive_of_iso (b X)
      exact Functor.additive_of_comp_faithful _ I
    linear_left X := by
      let := Functor.linear_of_iso k (b X)
      exact linear_of_comp_faithful k _ I
    linear_right m := by
      let := Functor.linear_of_iso k (e m)
      exact linear_of_comp_faithful k _ I
    leftExact_right m := by
      let := preservesFiniteLimits_of_natIso (e m)
      exact preservesFiniteLimits_of_reflects_of_preserves _ I
    rightExact_right m := by
      let := preservesFiniteColimits_of_natIso (e m)
      exact preservesFiniteColimits_of_reflects_of_preserves _ I }

end CatLib.StableImage
