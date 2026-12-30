/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:30:13 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Deligne.MatrixFrame
public import CatLib.CategoryTheory.Dagger.Deligne.PairFrame
public import CatLib.CategoryTheory.Dagger.Deligne.Completion
public import CatLib.FusionCategory.Deligne.Matrix
public import CatLib.FusionCategory.IsotypicBasis

/-! # The unitary Deligne product of unitary fusion categories -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CStarCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1000000

/-- Use one representative of each simple class, orthogonalizing each
direct sum isomorphism by the positive square root of its Gram matrix. -/
def DaggerFrame.ofFusion (C : Type*) [Category* C] [FusionCategory ℂ C] [CStarCategory C] :
    DaggerFrame (fun i : SimpleClass C => i.rep) := by
  choose n v e using exists_rep_decomposition ℂ (C := C)
  let S (X : C) (i : Fin (n X)) := (v X i).rep
  let R (X : C) : Resolution (S X) X := {
    proj := fun i => (e X).some.hom ≫ biproduct.π (S X) i
    incl := fun i => biproduct.ι (S X) i ≫ (e X).some.inv
    self := fun _ => by simp
    other := fun {i j} h => by simp [biproduct.ι_π_ne _ h]
    total := by
      simp only [Category.assoc,← Preadditive.comp_sum]
      simp only [← Category.assoc (biproduct.π (S X) _),← Preadditive.sum_comp,biproduct.total,
        Category.id_comp,Iso.hom_inv_id] }
  refine {
    scalar := fun i => Semisimple.simpleScalar ℂ i.rep
    restore := fun _ f => Semisimple.simpleScalar_smul_id ℂ f
    disjoint := ?_
    index := fun X => Fin (n X)
    label := v
    parts := fun X => (R X).orthogonal
    adjoint := fun X => (R X).orthogonal_proj }
  intro i j h f
  by_contra hf
  let := isIso_of_hom_simple hf
  exact h (i.of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨asIso f⟩).trans j.of_rep))

namespace DeligneTensorProduct

universe v
variable (C D : Type*) [Category.{v} C] [Category.{v} D]
  [UnitaryFusionCategory C] [UnitaryFusionCategory D]

attribute [local instance] fusionProductCategory

/-- The product has the original matrix-model associator and unitors.
The dagger acts by conjugate transpose and takes the dagger in both factors. -/
@[instance_reducible] def unitaryProduct : UnitaryFusionCategory (FusionProduct ℂ C D) := by
  let R := ((DaggerFrame.ofFusion C).tensor (DaggerFrame.ofFusion D)).matrixFrame
  let := R.cstar
  exact UnitaryFusionCategory.ofExisting _

end DeligneTensorProduct
end CatLib
