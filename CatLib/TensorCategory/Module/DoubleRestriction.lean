/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-20 00:16:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.TransportMark

/-! # Recovery of a module after successive restrictions -/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear

open Functor.OplaxLeftLinear Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
open Functor.OplaxMonoidal

variable {B D M : Type*} [Category* B] [Category* D] [Category* M]
    [MonoidalCategory B] [MonoidalCategory D] [s : MonoidalLeftAction D M]

private theorem identity_linear :
    Nonempty (@Functor.LeftLinear M M _ _ (𝟭 M) D _ _ s (action (𝟭 D) M)) := by
  let t := action (𝟭 D) M
  let := s
  let u : @Functor.LaxLeftLinear M M _ _ (𝟭 M) D _ _ s t :=
    @Functor.LaxLeftLinear.mk M M _ _ (𝟭 M) D _ _ s t (fun _ _ => 𝟙 _)
      (by intro X Y f m; exact (Category.comp_id _).trans (Category.id_comp _).symm)
      (by intro X m n f; exact (Category.comp_id _).trans (Category.id_comp _).symm)
      (by
        intro X Y m
        change 𝟙 _ ≫ (αₗ X Y m).hom =
          (𝟙 (X ⊗ Y) ⊵ₗ m ≫ (αₗ X Y m).hom) ≫ X ⊴ₗ (𝟙 (Y ⊙ₗ m)) ≫ 𝟙 _
        simp)
      (by
        intro m
        change 𝟙 (𝟙_ D) ⊵ₗ m ≫ (λₗ[D] m).hom = 𝟙 _ ≫ (λₗ[D] m).hom
        simp)
  exact ⟨@ModuleInternalHom.leftLinearOfIsIso D M _ _ _ s M _ t (𝟭 M) u
    (fun X m => inferInstanceAs (IsIso (𝟙 (X ⊙ₗ m))))⟩

/-- Restrict along a monoidal equivalence and back. The underlying
functor of the resulting equivalence is the identity. -/
theorem round (e : B ≌ D) [e.functor.Monoidal] :
    letI := e.inverseMonoidal
    Nonempty (@ModuleEquivalence D M M _ _ _ _ s
      (letI := action e.functor M; action e.inverse M)) := by
  let := e.inverseMonoidal
  let : e.counitIso.hom.IsMonoidal := inferInstanceAs e.counit.IsMonoidal
  obtain ⟨y⟩ := identity_linear (M := M) (D := D)
  obtain ⟨l,_⟩ := MarkedTriangle.mark e.functor e.inverse (𝟭 D) e.counitIso (𝟭 M) y
  let T := (letI := action e.functor M; action e.inverse M)
  exact ⟨@ModuleEquivalence.mk D M M _ _ _ _ s T
    (@ModuleFunctor.mk D _ _ M M _ _ s T (𝟭 M) l) (inferInstanceAs (𝟭 M).IsEquivalence)⟩

end CatLib.RestrictAction
