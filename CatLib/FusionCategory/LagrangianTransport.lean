/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:46:13 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Condensation
public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.TensorCategory.Module.SeparableFunctor
public import CatLib.TensorCategory.BraidedAutoequivalence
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

omit [Preadditive C] [Preadditive D] in
/-- A braided tensor functor preserves commutativity and carries a separability
section through its tensor comparison. It need not preserve connectedness. -/
theorem IsEtaleAlgebraObject.map (F : C ⥤ D) [F.Braided] {A : C} [MonObj A]
    (h : IsEtaleAlgebraObject A) : IsEtaleAlgebraObject (F.obj A) := by
  let := h.1
  exact ⟨inferInstance, h.2.map F A⟩

/-- A fully faithful linear braided tensor functor takes connected étale
algebras to connected étale algebras, carrying the section of `μ` by its tensorator. -/
theorem IsConnectedEtaleAlgebraObject.map (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) :
    IsConnectedEtaleAlgebraObject k (F.obj A) := by
  exact ⟨h.1.map F, (tensorUnitHomEquiv (k := k) F ff A).finrank_eq.symm.trans h.2⟩

/-- Algebra isomorphisms transport étaleness and preserve dim Hom(𝟙,A). -/
theorem IsConnectedEtaleAlgebraObject.of_iso {A B : C} [MonObj A] [MonObj B]
    (e : A ≅ B) [IsMonHom e.hom] (h : IsConnectedEtaleAlgebraObject k A) :
    IsConnectedEtaleAlgebraObject k B := by
  refine ⟨⟨⟨?_⟩, h.1.2.of_iso e⟩, (Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq.symm.trans h.2⟩
  apply (cancel_epi (e.hom ⊗ₘ e.hom)).mp
  rw [BraidedCategory.braiding_naturality_assoc, ← IsMonHom.mul_hom,
    ← Category.assoc, h.1.1.mul_comm]

section Fusion
variable {V W : Type*} [Category* V] [Category* W] [FusionCategory k V] [FusionCategory k W]
  [IsAlgClosed k] [BraidedCategory V] [BraidedCategory W]

/-- A commutative algebra B is Lagrangian if it is isomorphic as an
algebra to a Lagrangian A. The iso transports the bimodule section of μ. -/
theorem IsLagrangianAlgebra.of_iso {A B : V} [MonObj A] [MonObj B]
    (e : A ≅ B) [IsMonHom e.hom] (h : IsLagrangianAlgebra k A) : IsLagrangianAlgebra k B := by
  refine ⟨h.1.of_iso e, ?_⟩
  rw [← fusionFPDim_iso k e, h.2]

/-- If F : V ≃ W is a linear tensor equivalence and F(A) is Lagrangian,
then a commutative A is Lagrangian. This also applies when F reverses the braiding. -/
theorem IsLagrangianAlgebra.of_map (e : V ≌ W) [e.functor.Monoidal] [e.functor.Linear k]
    {A : V} [MonObj A] [IsCommMonObj A] (h : IsLagrangianAlgebra k (e.functor.obj A)) :
    IsLagrangianAlgebra k A := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let := e.inverseMonoidal
  let i := (e.mapMon.unitIso.app (Mon.mk A)).symm
  let f : e.inverse.obj (e.functor.obj A) ≅ A := (Mon.forget V).mapIso i
  let : IsMonHom f.hom := i.hom.isMonHom_hom
  have sep := h.1.1.2.map e.inverse _
  refine ⟨⟨⟨inferInstance, sep.of_iso f⟩, ?_⟩, ?_⟩
  · exact (tensorUnitHomEquiv (k := k) e.functor e.fullyFaithfulFunctor A).finrank_eq.trans h.1.2
  · rw [← fusionFPDim_map k e.functor (fun X Y => (Functor.Monoidal.μIso _ X Y).symm)
      (Functor.Monoidal.εIso _).symm, h.2, fusionGlobalFPDim_equivalence k e]

/-- A braided tensor equivalence carries a Lagrangian algebra `A` to `F(A)`,
preserving its separability section, connectedness and dimension equality. -/
theorem IsLagrangianAlgebra.map (e : V ≌ W) [e.functor.Braided] [e.functor.Linear k]
    {A : V} [MonObj A] (h : IsLagrangianAlgebra k A) : IsLagrangianAlgebra k (e.functor.obj A) := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨h.1.map e.functor e.fullyFaithfulFunctor, ?_⟩
  rw [fusionFPDim_map k e.functor (fun X Y => (Functor.Monoidal.μIso _ X Y).symm)
    (Functor.Monoidal.εIso _).symm, h.2, fusionGlobalFPDim_equivalence k e]

/-- A linear braided equivalence F : V ≃ W realizes every Lagrangian
B in W as F(A) for a Lagrangian A in V, up to algebra isomorphism. -/
theorem IsLagrangianAlgebra.exists_preimage (e : V ≌ W) [e.functor.Braided] [e.functor.Linear k]
    {B : Mon W} (h : IsLagrangianAlgebra k B.X) :
    ∃ A : Mon V, IsLagrangianAlgebra k A.X ∧ Nonempty (B ≅ e.functor.mapMon.obj A) := by
  let := e.inverseMonoidal
  let : e.symm.functor.Braided := inverseBraided e
  let : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  exact ⟨e.inverse.mapMon.obj B, h.map e.symm, ⟨(e.mapMon.counitIso.app B).symm⟩⟩
end Fusion
end CatLib
