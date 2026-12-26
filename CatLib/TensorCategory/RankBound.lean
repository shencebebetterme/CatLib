/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.CategoryTheory.Semisimple.Exact
public import CatLib.TensorCategory.SplittingFamily.Laws
public import CatLib.TensorCategory.Center.Factorization
public import CatLib.TensorCategory.FusionMultiplicity
public import CatLib.TensorCategory.SimpleClassFunctor
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Monoidal.Linear
public import CatLib.TensorCategory.Pivotal.Chosen
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import CatLib.TensorCategory.TensorPower
public import CatLib.TensorCategory.Center.Averaging.ForgetMultiplicity
public import CatLib.TensorCategory.Center.FusionPivotal
public import CatLib.Modular.Data.RankBound
public import CatLib.TensorCategory.FPdimNat
public import CatLib.TensorCategory.GlobalDimSpherical
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Tactic.Group

@[expose] public section
open CatLib
/-! # Fusion categories of integral Frobenius–Perron dimension: the dimension is bounded by the rank -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

namespace FrobeniusPerron

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsFusion k C]

/-- The Frobenius–Perron dimension of an object of a fusion category is the sum over the
classes of simple objects of the multiplicity of the class in the object times the dimension
of the class. -/
theorem FPdim_eq_sum_finrank_mul [Fintype (SimpleClass C)] (Y : C) :
    FPdim Y = ∑ x : SimpleClass C, (Module.finrank k (x.rep ⟶ Y) : ℝ) * FPdim x.rep := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  classical
  have := AdmitsLocallyFinite.hasKernels k C
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨χ, hχ⟩ := exists_ringHom_eq_FPdim k (C := C)
  rw [← hχ, GrothendieckRing.mk_eq_sum_finrank_zsmul (k := k) (fun a : SimpleClass C => a.rep)
      SimpleClass.homOrthogonal_out (fun Y hY => SimpleClass.exists_iso_rep Y hY) Y,
    map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_zsmul, hχ, zsmul_eq_mul, Int.cast_natCast]

omit [IsAlgClosed k] in
/-- The representative of the class of the unit object has Frobenius–Perron dimension `1`. -/
theorem FPdim_unit_out : FPdim (SimpleClass.unit C k).rep = 1 := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  rw [FPdim_eq_of_iso e, FPdim_unit k]

omit [IsAlgClosed k] in
/-- Dual classes of simple objects have the same Frobenius–Perron dimension. -/
theorem FPdim_dual_out (x : SimpleClass C) :
    FPdim (SimpleClass.dual k x).rep = FPdim x.rep := by
  let _ := AdmitsMultitensor.rigidCategory k C
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k x (x.repᘁ)
  rw [FPdim_eq_of_iso e]
  exact GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k x.rep (x.repᘁ)

end FrobeniusPerron

end CatLib.TensorCategory
