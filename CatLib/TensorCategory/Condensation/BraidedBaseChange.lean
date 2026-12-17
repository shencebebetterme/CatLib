/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:26:44 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.ModuleTensorator
public import CatLib.TensorCategory.Condensation.ReverseTensor
public import CatLib.TensorCategory.Module.RightModuleTransport
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # Transport of condensation tensor products

For a lax braided functor `F`, the quotient comparisons assemble into a
lax monoidal functor `C_A → D_{F(A)}`. If `F` is strong braided and preserves
coequalizers, then `F(M) ⊗_{F(A)} F(N) ≅ F(M ⊗_A N)`. This applies in
particular to braided equivalences and their induced module equivalences.
-/
@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  (F : C ⥤ D)

section Lax
variable [F.LaxBraided] (A : CommMon C)
local notation "G" => laxImage F A.toMon
local instance baseSourceComm : IsCommMonObj A.toMon.X := A.comm
local instance baseImageComm : IsCommMonObj (F.mapMon.obj A.toMon).X := (F.mapCommMon.obj A).comm

local notation "V" => Monad.forget (rightModuleMonad A.toMon.X)
local notation "U" => Monad.forget (rightModuleMonad (Mon.X (F.mapMon.obj A.toMon)))

/-- The regular module `F(A)_{F(A)}` is the image of `A_A`. -/
def imageUnitIso : 𝟙_ (RightModules (F.mapMon.obj A.toMon).X) ≅ (G).obj (𝟙_ _) :=
  Monad.Algebra.isoMk (Iso.refl _) (by
    change 𝟙 _ ▷ _ ≫ μ F A.X A.X ≫ F.map _ = (μ F A.X A.X ≫ F.map _) ≫ 𝟙 _
    simp)

/-- Relative tensor products provide the lax tensorator of base change,
with `μ_G ∘ q' = F(q) ∘ μ_F` on carriers. -/
instance laxImageLaxMonoidal : (G).LaxMonoidal := by
  letI : ((G) ⋙ U).LaxMonoidal := (inferInstance : ((V) ⋙ F).LaxMonoidal)
  letI (M N : RightModules (F.mapMon.obj A.toMon).X) : Epi (μ U M N) := by
    rw [forget_tensorator]; infer_instance
  letI (M N P : RightModules (F.mapMon.obj A.toMon).X) : Epi (μ U M N ▷ (U).obj P) := by
    rw [forget_tensorator]; infer_instance
  apply laxMonoidalOfComposite (G) U (imageUnitIso F A).hom (laxImageTensorator F A)
  · change (_ ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _ = ε F ≫ F.map (_ ≫ (𝟙 _ ≫ 𝟙 _))
    simp
    rfl
  · intro M N
    change μ U _ _ ≫ (laxImageTensorator F A M N).f = μ F M.A N.A ≫ F.map (μ V M N)
    rw [forget_tensorator, quotient_laxImageTensorator, forget_tensorator]
end Lax

section Strong
variable [F.Braided] (A : CommMon C)
local notation "G" => laxImage F A.toMon
local instance strongSourceComm : IsCommMonObj A.toMon.X := A.comm
local instance strongImageComm : IsCommMonObj (F.mapMon.obj A.toMon).X := (F.mapCommMon.obj A).comm
variable (M N : RightModules A.X)

/-- The tensorators of `F` identify the two parallel pairs expressing
balancing over `A` and over `F(A)`. -/
def imageBalanceIso :
    parallelPair (((G).obj M).a ▷ ((G).obj N).A)
        ((α_ _ _ _).hom ≫ ((G).obj M).A ◁ ((G).obj N).action.braidedLeftAction) ≅
      parallelPair (F.map (M.a ▷ N.A)) (F.map ((α_ _ _ _).hom ≫ M.A ◁ N.action.braidedLeftAction)) :=
  parallelPairIso _ _ _ _
    (whiskerRightIso (μIso F M.A A.X) (F.obj N.A) ≪≫ μIso F (M.A ⊗ A.X) N.A)
    (μIso F M.A N.A) (by
      change (μ F M.A A.X ≫ F.map M.a) ▷ _ ≫ μ F M.A N.A = (_ ≫ _) ≫ _
      rw [comp_whiskerRight, Category.assoc, μ_natural_left, Category.assoc]
      rfl) (by
      change ((α_ _ _ _).hom ≫ F.obj M.A ◁ ((G).obj N).action.braidedLeftAction) ≫ μ F M.A N.A =
        (μ F M.A A.X ▷ F.obj N.A ≫ μ F (M.A ⊗ A.X) N.A) ≫ F.map _
      rw [laxImage_leftAction, whiskerLeft_comp, Category.assoc, Category.assoc, μ_natural_right,
        F.map_comp, Category.assoc, Functor.LaxMonoidal.associativity_assoc]
      rfl)

variable [PreservesColimitsOfShape WalkingParallelPair F]
/-- Preservation of the balancing coequalizer identifies the two carrier objects. -/
def imageTensorIso : (((G).obj M ⊗ (G).obj N).A) ≅ F.obj (M ⊗ N).A :=
  HasColimit.isoOfNatIso (imageBalanceIso F A M N) ≪≫ PreservesCoequalizer.iso F _ _

theorem imageTensorIso_hom : (imageTensorIso F A M N).hom = (laxImageTensorator F A M N).f := by
  apply (cancel_epi (tensorQuotient ((G).obj M) ((G).obj N))).mp
  rw [quotient_laxImageTensorator]
  change colimit.ι _ WalkingParallelPair.one ≫ (HasColimit.isoOfNatIso _).hom ≫ _ = _
  rw [HasColimit.ι_isoOfNatIso_hom_assoc]
  change μ F M.A N.A ≫ coequalizer.π _ _ ≫ coequalizerComparison _ _ F = _
  rw [ι_comp_coequalizerComparison]
  rfl

/-- A strong braided functor preserving coequalizers acts by a strong tensor
functor on module categories, with `FM ⊗_{FA} FN ≅ F(M ⊗_A N)`. -/
instance laxImageMonoidal : (G).Monoidal := by
  letI : IsIso (ε (G)) := (imageUnitIso F A).isIso_hom
  letI (P Q : RightModules A.X) : IsIso (μ (G) P Q) := by
    let U := (rightModuleMonad (F.mapMon.obj A.toMon).X).forget
    let : IsIso (U.map (μ (G) P Q)) := by
      change IsIso (laxImageTensorator F A P Q).f
      rw [← imageTensorIso_hom]
      infer_instance
    exact isIso_of_reflects_iso _ U
  exact Functor.Monoidal.ofLaxMonoidal _

end Strong

/-- Base change along a braided tensor functor preserving coequalizers
preserves the tensor unit and the balanced product over every commutative algebra. -/
@[instance_reducible] def mapAlgebraMonoidal [F.Braided] [PreservesColimitsOfShape WalkingParallelPair F]
    (A : C) [MonObj A] [IsCommMonObj A] :
    letI : IsCommMonObj (F.obj A) := (F.mapCommMon.obj (CommMon.mk A)).comm
    (mapAlgebra F A).Monoidal := by
  exact laxImageMonoidal F (CommMon.mk A)

/-- Base change also preserves the product defined by the inverse crossing,
whose left action on a right module is `ρ ∘ c⁻¹`. -/
@[instance_reducible] def mapAlgebraNegativeMonoidal [F.Braided]
    [PreservesColimitsOfShape WalkingParallelPair F] (A : C) [MonObj A] [IsCommMonObj A] :
    letI : IsCommMonObj (F.obj A) := (F.mapCommMon.obj (CommMon.mk A)).comm
    letI := negativeMonoidal A
    letI := negativeMonoidal (F.obj A)
    (mapAlgebra F A).Monoidal := by
  have h (X Y : C) : μ F X Y ≫ F.map (β_ Y X).inv = (β_ (F.obj Y) (F.obj X)).inv ≫ μ F Y X := by
    apply (cancel_mono (F.map (β_ Y X).hom)).mp
    rw [Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id,
      Category.assoc, Functor.LaxBraided.braided, Iso.inv_hom_id_assoc]
  let m : F.Monoidal := inferInstance
  let comm := commutative_reverse A
  letI := reverseBraiding C
  letI := reverseBraiding D
  letI : F.Braided := { m with braided := h }
  exact mapAlgebraMonoidal F A

end CatLib.RightModules
