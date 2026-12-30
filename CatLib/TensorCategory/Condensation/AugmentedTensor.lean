/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:30:20 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.AugmentedModules
public import CatLib.CategoryTheory.MonadPresentation
public import CatLib.TensorCategory.Condensation.TensorRightExact
public import CatLib.TensorCategory.Condensation.FreeBraiding

/-! # Tensor extension along a character of a commutative algebra

The left adjoint to restriction along χ has an oplax tensorator. Its
values on free modules are the ordinary tensor comparison. Two uses of
the canonical coequalizer presentation extend this to all modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits
open Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D] (A : Mon D)
    [IsCommMonObj A.X] [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)] (χ : A ⟶ Mon.trivial D)
local notation "T" => rightModuleMonad A.X
local notation "s" => scalarAction A χ
local notation "L" => FunctorMonadAction.extension (s)

/-- The oplax structure obtained by taking mates of the restriction tensorator. -/
instance scalarExtensionOplax : (L).OplaxMonoidal := (s).augmentationAdjunction.leftAdjointOplaxMonoidal

/-- The oplax comparison on representatives of both module quotients. -/
@[reassoc] theorem quotient_scalarExtension_δ (M N : RightModules A.X) :
    tensorQuotient M N ≫ (s).quotient (M ⊗ N) ≫ δ (L) M N =
      (s).quotient M ⊗ₘ (s).quotient N := by
  let adj := (s).augmentationAdjunction
  have w := (adj.homEquiv _ _).apply_symm_apply
    ((adj.unit.app M ⊗ₘ adj.unit.app N) ≫ Functor.LaxMonoidal.μ (restrictCharacter A χ) _ _)
  change adj.homEquiv _ _ (δ (L) M N) = _ at w
  rw [adj.homEquiv_unit] at w
  have eq := congrArg Monad.Algebra.Hom.f w
  simp only [Monad.Algebra.comp_f] at eq
  rw [(s).augmentationAdjunction_unit] at eq
  change (s).quotient (M ⊗ N) ≫ δ (L) M N =
    (adj.unit.app M ⊗ₘ adj.unit.app N).f ≫ restrictTensorMap A χ _ _ at eq
  rw [eq]
  have nat := Functor.LaxMonoidal.μ_natural (T).forget (adj.unit.app M) (adj.unit.app N)
  simp only [forget_tensorator] at nat
  erw [← Category.assoc, ← nat, Category.assoc, quotient_restrictTensorMap, Category.comp_id]
  exact congrArg₂ MonoidalCategory.tensorHom ((s).augmentationAdjunction_unit M) ((s).augmentationAdjunction_unit N)

@[reassoc] theorem quotient_scalarExtension_η :
    (s).quotient (𝟙_ (RightModules A.X)) ≫ η (L) = χ.hom := by
  let adj := (s).augmentationAdjunction
  have w := (adj.homEquiv _ _).apply_symm_apply (Functor.LaxMonoidal.ε (restrictCharacter A χ))
  change adj.homEquiv _ _ (η (L)) = _ at w
  rw [adj.homEquiv_unit] at w
  have eq := congrArg Monad.Algebra.Hom.f w
  simp only [Monad.Algebra.comp_f] at eq
  rw [(s).augmentationAdjunction_unit] at eq
  exact eq

/-- After the canonical free comparisons, the oplax tensorator is the identity. -/
theorem scalarExtension_freeTensor (X Y : D) :
    ((s).freeIso (X ⊗ Y)).inv ≫ (L).map (δ (T).free X Y) ≫ δ (L) ((T).free.obj X) ((T).free.obj Y) =
      ((s).freeIso X).inv ⊗ₘ ((s).freeIso Y).inv := by
  change ((T).η.app (X ⊗ Y) ≫ (s).quotient ((T).free.obj (X ⊗ Y))) ≫ (s).map _ ≫ _ =
    ((T).η.app X ≫ (s).quotient ((T).free.obj X)) ⊗ₘ ((T).η.app Y ≫ (s).quotient ((T).free.obj Y))
  rw [Category.assoc, (s).quotient_map_assoc]
  change (T).η.app (X ⊗ Y) ≫ (δ (T).free X Y).f ≫ _ = _
  rw [unit_freeCotensorator_assoc, quotient_scalarExtension_δ, tensorHom_comp_tensorHom]

private theorem scalarExtension_freeUnit :
    ((s).freeIso (𝟙_ D)).inv ≫ (L).map (freeTensorUnitIso A.X).hom ≫ η (L) = 𝟙 _ := by
  change ((T).η.app (𝟙_ D) ≫ (s).quotient ((T).free.obj (𝟙_ D))) ≫ (s).map _ ≫ _ = _
  rw [Category.assoc, (s).quotient_map_assoc]
  change ((ρ_ (𝟙_ D)).inv ≫ (𝟙_ D) ◁ MonObj.one (X := A.X)) ≫ (λ_ A.X).hom ≫
    (s).quotient (𝟙_ (RightModules A.X)) ≫ η (L) = 𝟙 _
  rw [quotient_scalarExtension_η, Category.assoc, leftUnitor_naturality_assoc, IsMonHom.one_hom]
  change _ ≫ _ ≫ 𝟙 _ = _
  monoidal

/-- Tensoring by a free module on the left preserves coequalizers. On
carriers it is ordinary left tensoring, by the free tensor comparison. -/
theorem tensorLeft_free_preservesCoequalizers (X : D) :
    PreservesColimitsOfShape WalkingParallelPair (tensorLeft ((T).free.obj X)) := by
  let : PreservesColimitsOfShape WalkingParallelPair ((T) : D ⥤ D) :=
    inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (tensorRight A.X))
  let e : (T).forget ⋙ tensorLeft X ≅ tensorLeft ((T).free.obj X) ⋙ (T).forget :=
    NatIso.ofComponents (fun M => (T).forget.mapIso (freeTensorIso A.X X M))
      (fun {M N} f => by
        change X ◁ f.f ≫ (freeTensorIso A.X X N).hom.f =
          (freeTensorIso A.X X M).hom.f ≫ (((T).free.obj X) ◁ f).f
        rw [freeTensorIso_hom, freeTensorIso_hom, Category.assoc, whisker_exchange_assoc]
        have h := Functor.LaxMonoidal.μ_natural_right (T).forget ((T).free.obj X) f
        rw [forget_tensorator, forget_tensorator] at h
        exact congrArg (fun a => (T).η.app X ▷ M.A ≫ a) h)
  let : PreservesColimitsOfShape WalkingParallelPair (tensorLeft ((T).free.obj X) ⋙ (T).forget) :=
    preservesColimitsOfShape_of_natIso e
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (T).forget

/-- Extension along a character of a commutative algebra is strong monoidal. -/
@[instance_reducible] def scalarExtensionMonoidal : (L).Monoidal := by
  let : PreservesColimitsOfShape WalkingParallelPair ((T) : D ⥤ D) :=
    inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (tensorRight A.X))
  let : (L).IsLeftAdjoint := (s).augmentationAdjunction.isLeftAdjoint
  letI : IsIso (η (L)) := by
    let a := ((s).freeIso (𝟙_ D)).symm ≪≫ (L).mapIso (freeTensorUnitIso A.X)
    have eq : a.hom ≫ η (L) = 𝟙 _ := by
      simpa only [a, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc] using scalarExtension_freeUnit A χ
    rw [← Iso.eq_inv_comp] at eq
    rw [eq]
    infer_instance
  have free (X Y : D) : IsIso (δ (L) ((T).free.obj X) ((T).free.obj Y)) := by
    let a := ((s).freeIso (X ⊗ Y)).symm ≪≫ (L).mapIso (asIso (δ (T).free X Y))
    have eq : a.hom ≫ δ (L) ((T).free.obj X) ((T).free.obj Y) = ((s).freeIso X).inv ⊗ₘ ((s).freeIso Y).inv := by
      simpa only [a, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Category.assoc] using
        scalarExtension_freeTensor A χ X Y
    rw [← Iso.eq_inv_comp] at eq
    rw [eq]
    infer_instance
  have first (X : D) (N : RightModules A.X) : IsIso (δ (L) ((T).free.obj X) N) := by
    let t : tensorLeft ((T).free.obj X) ⋙ L ⟶ L ⋙ tensorLeft ((L).obj ((T).free.obj X)) := {
      app M := δ (L) _ M
      naturality _ _ f := (δ_natural_right (L) _ f).symm }
    let := tensorLeft_free_preservesCoequalizers A X
    exact MonadAlgebras.isIso_app_of_free (T).adj t (free X) N
  letI (M N : RightModules A.X) : IsIso (δ (L) M N) := by
    let t : tensorRight N ⋙ L ⟶ L ⋙ tensorRight ((L).obj N) := {
      app M := δ (L) M N
      naturality _ _ f := (δ_natural_left (L) f N).symm }
    let := tensorRight_preservesCoequalizers N
    exact MonadAlgebras.isIso_app_of_free (T).adj t (fun X => first X N) M
  exact Functor.Monoidal.ofOplaxMonoidal _

end CatLib.RightModules
