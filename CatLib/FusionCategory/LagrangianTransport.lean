module

public import CatLib.FusionCategory.Dimension.Condensation
public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.TensorCategory.Module.SeparableFunctor
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-! # Transport of étale and Lagrangian algebras

A fully faithful linear braided tensor functor preserves connected étale
algebras. For an equivalence the ambient global FP dimension also agrees,
so the image of a Lagrangian algebra is Lagrangian.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

/-- Full faithfulness identifies `Hom(𝟙,A)` with `Hom(𝟙,F(A))`
through the tensor unit comparison. -/
def tensorUnitHomEquiv (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) (A : C) : (𝟙_ C ⟶ A) ≃ₗ[k] (𝟙_ D ⟶ F.obj A) :=
  (LinearEquiv.ofBijective (F.mapLinearMap k) (ff.map_bijective _ _)).trans
    (Linear.homCongr k (Functor.Monoidal.εIso F).symm (Iso.refl _))

/-- A fully faithful linear braided tensor functor takes connected étale
algebras to connected étale algebras, carrying the section of `μ` by its tensorator. -/
theorem IsConnectedEtaleAlgebraObject.map (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) :
    IsConnectedEtaleAlgebraObject k (F.obj A) := by
  let := h.1.1
  exact ⟨⟨inferInstance, h.1.2.map F A⟩, (tensorUnitHomEquiv (k := k) F ff A).finrank_eq.symm.trans h.2⟩

section Fusion
variable {V W : Type*} [Category* V] [Category* W] [FusionCategory k V] [FusionCategory k W]
  [IsAlgClosed k] [BraidedCategory V] [BraidedCategory W]

/-- A braided tensor equivalence carries a Lagrangian algebra `A` to `F(A)`,
preserving its separability section, connectedness and dimension equality. -/
theorem IsLagrangianAlgebra.map (e : V ≌ W) [e.functor.Braided] [e.functor.Linear k]
    {A : V} [MonObj A] (h : IsLagrangianAlgebra k A) : IsLagrangianAlgebra k (e.functor.obj A) := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨h.1.map e.functor e.fullyFaithfulFunctor, ?_⟩
  rw [fusionFPDim_map k e.functor (fun X Y => (Functor.Monoidal.μIso _ X Y).symm)
    (Functor.Monoidal.εIso _).symm, h.2, fusionGlobalFPDim_equivalence k e]
end Fusion
end CatLib
