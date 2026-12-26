/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon.Balancing
public import CatLib.TensorCategory.Ribbon
public import CatLib.TensorCategory.PivotalOfDuals
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.TensorCategory.Pivotal.Twist
public import CatLib.Modular.Vafa
public import CatLib.TensorCategory.SimpleClassSum
public import CatLib.FusionCategory.Unitarity.Linear.Positive
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
open CatLib
/-! # The reverse of a braided monoidal category -/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- The braided monoidal category `M` with its braiding reversed: the same objects, morphisms
and tensor product as `M`, with the braiding `c'_{X,Y} = (c_{Y,X})⁻¹`. -/
def RevBraided (M : Type u) : Type u := M

namespace RevBraided

variable {M : Type u} [Category.{v} M]

instance : Category.{v} (RevBraided M) := inferInstanceAs (Category.{v} M)

instance [Preadditive M] : Preadditive (RevBraided M) := inferInstanceAs (Preadditive M)

instance {k : Type w} [Semiring k] [Preadditive M] [Linear k M] : Linear k (RevBraided M) :=
  inferInstanceAs (Linear k M)

instance [MonoidalCategory M] : MonoidalCategory (RevBraided M) :=
  inferInstanceAs (MonoidalCategory M)

instance [MonoidalCategory M] [BraidedCategory M] : BraidedCategory (RevBraided M) :=
  reverseBraiding M

instance {k : Type w} [Field k] [Preadditive M] [Linear k M] [MonoidalCategory M]
    [AdmitsFusion k M] : AdmitsFusion k (RevBraided M) :=
  inferInstanceAs (AdmitsFusion k M)

section Braided

variable [MonoidalCategory M] [BraidedCategory M]

/-- Two objects centralize each other for the reverse braiding if and only if they do for the
braiding. -/
theorem centralize_iff (X Y : RevBraided M) : Centralizes X Y ↔ Centralizes (C := M) X Y := by
  let b : ∀ A B : M, A ⊗ B ≅ B ⊗ A := fun A B => @BraidedCategory.braiding M _ _ _ A B
  change (b Y X).inv ≫ (b X Y).inv = 𝟙 _ ↔ (b X Y).hom ≫ (b Y X).hom = 𝟙 _
  constructor
  · intro h
    have := congrArg (fun f => (b X Y).hom ≫ (b Y X).hom ≫ f) h
    simpa using this.symm
  · intro h
    have := congrArg (fun f => f ≫ (b Y X).inv ≫ (b X Y).inv) h
    simpa using this.symm

/-- The centralizer of a class of objects for the reverse braiding is its centralizer for the
braiding. -/
theorem centralizer_eq (P : ObjectProperty M) :
    braidedCentralizer (C := RevBraided M) P = braidedCentralizer (C := M) P := by
  funext X
  exact propext (forall_congr' fun Y => imp_congr_right fun _ => centralize_iff X Y)

variable (M) in
/-- The Müger centre for the reverse braiding is the Müger centre. -/
theorem mugerCenter_eq : mugerCenter (RevBraided M) = mugerCenter M :=
  centralizer_eq (M := M) ⊤

/-- The Müger centre is trivial for the reverse braiding if and only if it is trivial for the
braiding. -/
theorem hasTrivialMugerCenter_iff [Preadditive M] :
    HasTrivialMugerCenter (RevBraided M) ↔ HasTrivialMugerCenter M := by
  unfold HasTrivialMugerCenter
  rw [mugerCenter_eq M]
  rfl

end Braided

section Functor

universe v' u'

variable {N : Type u'} [Category.{v'} N] (F : M ⥤ N)

/-- A functor `F : M ⥤ N`, as a functor between the categories with the reverse braidings. -/
def map : RevBraided M ⥤ RevBraided N :=
  F

instance [Preadditive M] [Preadditive N] [F.Additive] : (map F).Additive :=
  inferInstanceAs F.Additive

instance {k : Type w} [Semiring k] [Preadditive M] [Preadditive N] [Linear k M] [Linear k N]
    [F.Additive] [F.Linear k] : (map F).Linear k :=
  inferInstanceAs (F.Linear k)

variable [MonoidalCategory M] [MonoidalCategory N]

instance [F.Monoidal] : (map F).Monoidal :=
  inferInstanceAs F.Monoidal

/-- A braided functor is braided for the reverse braidings. -/
instance [BraidedCategory M] [BraidedCategory N] [F.Braided] : (map F).Braided where
  braided X Y := by
    have h := Functor.LaxBraided.braided (F := F) Y X
    change Functor.LaxMonoidal.μ F X Y ≫ F.map (@BraidedCategory.braiding M _ _ _ Y X).inv =
      (@BraidedCategory.braiding N _ _ _ (F.obj Y) (F.obj X)).inv ≫ Functor.LaxMonoidal.μ F Y X
    rw [Iso.eq_inv_comp, ← reassoc_of% h, ← F.map_comp, Iso.hom_inv_id, F.map_id,
      Category.comp_id]

end Functor

end RevBraided

end CatLib.TensorCategory
