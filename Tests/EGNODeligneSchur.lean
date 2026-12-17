/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:36:35 +08:00
-/
import CatLib.FusionCategory.Symmetric.DeligneSchur

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.Tannaka TensorPermutation

universe v u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {A : Type u} [SmallCategory A] [Abelian A] [Linear k A]
    [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A]
    [IsTensorCategory k A] [SymmetricCategory A]

example (h : ∀ X : A, ∃ (n : ℕ) (W : Type v) (_ : AddCommGroup W) (_ : Module k W)
      (_ : Nontrivial W) (π : Representation k (Equiv.Perm (Fin n)) W),
      ∀ Y : A, ∀ t : schurPoints k π X Y, t = 0) :
    IsSuperTannakian k A := isSuperTannakian_of_zero_schurPoints k h

example (h : HasSubexponentialGrowth A) :
    ∃ (F : A ⥤ ModuleCat.{u} k) (_ : F.Monoidal) (z : TensorAut F),
      IsSuperFiberFunctor F z ∧
      ∀ (G : A ⥤ ModuleCat.{u} k) [G.Monoidal] (t : TensorAut G), IsSuperFiberFunctor G t →
        ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
          z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X :=
  IsSuperTannakian.exists_unique_fiber k (h.isSuperTannakian k)

#print axioms Affine.MatrixDescent.ground_of_comparison
#print axioms FieldExtension.tensor_matrix
#print axioms FieldExtension.comparisonMatrix
#print axioms StructureMatrices.intertwines_tensor
#print axioms StructureMatrices.tensor_rebase
#print axioms IsSuperFiberFunctorOver.groundBasis
#print axioms GroundBasis.lift_of_matrix
#print axioms GroundBasis.lift_unit
#print axioms GroundBasis.lift_tensor
#print axioms FieldExtension.faithful
#print axioms FieldExtension.conservative
#print axioms GroundBasis.comparison
#print axioms GroundBasis.preserves_limits
#print axioms GroundBasis.preserves_colimits
#print axioms GroundBasis.monoidal
#print axioms GroundBasis.comparison_monoidal
#print axioms GroundBasis.involution
#print axioms GroundBasis.braided
#print axioms GroundBasis.superFiberFunctor
#print axioms SplittingTarget.specialize_closed
#print axioms isSuperTannakian_of_relations
#print axioms isSuperTannakian_of_zero_schurPoints
#print axioms HasSubexponentialGrowth.isSuperTannakian
#print axioms IsSuperTannakian.exists_unique_fiber
