/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:44:32 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Fusion
public import CatLib.TensorCategory.Condensation.FreeBraiding
public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor
public import CatLib.TensorCategory.Braided.Fusion

/-! # Braiding and transparency in de-equivariantization (EGNO 8.23.6 and 8.23.8) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction Limits Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

namespace EquivariantObject.RegularRep
universe u
variable (k G : Type u) [Field k] [Group G] (C : Type*) [Category* C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C]
    [∀ g : G, (act C g).Additive] [∀ g : G, (act C g).Linear k] [IsBraidedGroupAction G C]

/-- In a braided equivariantization the canonical representations are
transparent, since their underlying objects are finite sums of the tensor unit. -/
theorem transparent (V : FDRep k G) (X : EquivariantObject G C) :
    Centralizes (((functor k G C).obj V).1) X := by
  apply (forget G C).map_injective
  change (doubleBraiding (((functor k G C).obj V).1.obj) X.obj).hom = 𝟙 _
  let e := (frame k G C).basisIso V (Module.finBasis k V)
  have unit := Centralizes.biproduct_right (fun _ : Fin (Module.finrank k V) => 𝟙_ C)
    (fun _ => (Centralizes.unit_left X.obj).symm)
  exact (unit.of_mono_right e.hom).symm

end EquivariantObject.RegularRep

namespace RightModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (transparent : ∀ X : C, Centralizes X A)

/-- If the algebra centralizes the whole category, the ambient crossing
descends to every pair of modules, with both hexagons inherited from it. -/
@[instance_reducible] def braidedOfTransparent : BraidedCategory (RightModules A) := by
  let F := (rightModuleMonad A).forget
  let (M N : RightModules A) : Epi (μ F M N) := by rw [forget_tensorator]; infer_instance
  let (M N P : RightModules A) : Epi (μ F M N ▷ F.obj P) := by rw [forget_tensorator]; infer_instance
  let (M N P : RightModules A) : Epi (F.obj M ◁ μ F N P) := by rw [forget_tensorator]; infer_instance
  apply braidingOfEpiTensorators F (fun M N =>
    localCrossingIso M N (isLocalModule_of_centralizes _ (transparent M.A))
      (isLocalModule_of_centralizes _ (transparent N.A)))
  intro M N
  rw [forget_tensorator, forget_tensorator]
  exact tensorQuotient_localCrossing M N (isLocalModule_of_centralizes M (transparent M.A))

/-- The defining quotient diagram of EGNO (8.100). -/
@[reassoc] theorem quotient_braiding_of_transparent (M N : RightModules A) :
    letI := braidedOfTransparent A transparent
    tensorQuotient M N ≫ (β_ M N).hom.f = (β_ M.A N.A).hom ≫ tensorQuotient N M :=
  tensorQuotient_localCrossing M N (isLocalModule_of_centralizes M (transparent M.A))

/-- Free induction is braided for the descended braiding. -/
@[instance_reducible] def freeBraidedOfTransparent :
    letI := braidedOfTransparent A transparent
    (rightModuleMonad A).free.Braided := by
  letI := braidedOfTransparent A transparent
  refine { toMonoidal := inferInstance, braided := ?_ }
  intro X Y
  let F := (rightModuleMonad A).free
  change μ F X Y ≫ F.map (β_ X Y).hom = localCrossing (F.obj X) (F.obj Y)
    (isLocalModule_of_centralizes _ (transparent (F.obj X).A)) ≫ μ F Y X
  apply (cancel_epi (δ F X Y)).mp
  rw [Functor.Monoidal.δ_μ_assoc, ← Category.assoc, freeCotensorator_crossing,
    Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]

end RightModules

namespace Deequivariantization
open FiniteGroupRepresentations
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (F : FDRep k G ⥤ C) [F.Braided] [F.Additive] [F.Linear k]
    [F.Full] [F.Faithful]

/-- The image of the function algebra of a fully faithful braided
representation functor is connected étale. -/
theorem functionAlgebra_connectedEtale : IsConnectedEtaleAlgebraObject k (algebra F).X :=
  ⟨⟨Functor.isCommMonObj_obj (F := F) (M := (functionAlgebra k G).X), (functionAlgebra_separable k G).map F _⟩, functionAlgebra_connected F⟩

/-- For a Tannakian subcategory of the Müger center, all right modules over
the function algebra form a braided fusion category. -/
@[instance_reducible] def braidedFusion (central : ∀ (V : FDRep k G) (X : C), Centralizes X (F.obj V)) :
    BraidedFusionCategory k (Modules F) := by
  let A := (algebra F).X
  have et := functionAlgebra_connectedEtale F
  let := et.1.1
  let := RightModules.fusion k A et
  let := RightModules.braidedOfTransparent A (central (functionAlgebra k G).X)
  exact BraidedFusionCategory.ofExisting k _

end Deequivariantization
end CatLib
