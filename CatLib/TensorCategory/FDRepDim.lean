/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Dimensions of the representations of a finite group: quantum traces, and the sum of the squares
of the dimensions of the simple representations.
-/
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.TensorCategory.FDRep
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.FusionSystem
public import CatLib.TensorCategory.LengthFunction
public import CatLib.TensorCategory.SimpleClassSum
public import CatLib.TensorCategory.SplittingFamily.Laws
public import CatLib.TensorCategory.Pivotal.Chosen
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Ring

@[expose] public section
open CatLib
/-! # Dimensions of the representations of a finite group -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Module

universe u

section Regular

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

/-- A morphism from the regular representation is determined by the image of the unit of the
group algebra: it is the orbit morphism of that vector. -/
theorem fdRepOrbitHom_apply_one (V : FDRep k G)
    (f : FDRep.of (Representation.leftRegular k G) ⟶ V) :
    fdRepOrbitHom V (fdRepLin f (MonoidAlgebra.single (1 : G) (1 : k))) = f := by
  apply fdRepLin_injective
  have hcomm : ∀ (g : G) (x : MonoidAlgebra k G),
      fdRepLin f (Representation.leftRegular k G g x) = V.ρ g (fdRepLin f x) := by
    intro g x
    have h := f.comm g
    exact congrArg (fun φ => φ.hom.hom x) h
  show fdRepOrbitLin V _ = fdRepLin f
  apply MonoidAlgebra.lhom_ext'
  intro g
  refine LinearMap.ext_ring ?_
  show fdRepOrbitLin V _ (MonoidAlgebra.single g 1) = fdRepLin f (MonoidAlgebra.single g 1)
  rw [fdRepOrbitLin_single, one_smul, ← hcomm, Representation.ofMulAction_single, smul_eq_mul,
    mul_one]

/-- Evaluation at the unit of the group algebra, a linear isomorphism from the space of
morphisms from the regular representation of a finite group to a representation `V` onto `V`;
its inverse sends a vector to its orbit morphism. -/
noncomputable def fdRepRegularHomEquiv (V : FDRep k G) :
    (FDRep.of (Representation.leftRegular k G) ⟶ V) ≃ₗ[k] V where
  toFun f := fdRepLin f (MonoidAlgebra.single (1 : G) (1 : k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := fdRepOrbitHom V x
  left_inv f := fdRepOrbitHom_apply_one V f
  right_inv x := fdRepLin_orbitHom V x

/-- The morphisms from the regular representation of a finite group to a representation `V`
form a space of the dimension of `V`. -/
theorem fdRep_finrank_regular_hom (V : FDRep k G) :
    finrank k (FDRep.of (Representation.leftRegular k G) ⟶ V) = finrank k V :=
  (fdRepRegularHomEquiv V).finrank_eq

/-- The dimension of the regular representation of a finite group is the order of the
group. -/
theorem fdRep_finrank_regular :
    finrank k (FDRep.of (Representation.leftRegular k G)) = Nat.card G := by
  show finrank k (MonoidAlgebra k G) = Nat.card G
  rw [(MonoidAlgebra.coeffLinearEquiv (M := G) k).finrank_eq]
  have := Fintype.ofFinite G
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

variable (k G) [IsAlgClosed k] [NeZero (Nat.card G : k)]

/-- For a finite group whose order is invertible in an algebraically closed field, the squares
of the dimensions of the simple representations, one from each isomorphism class, add up to
the order of the group: the regular representation contains each simple representation as
many times as its dimension. -/
theorem fdRep_sum_sq_finrank [Fintype (SimpleClass (FDRep k G))] :
    ∑ a : SimpleClass (FDRep k G), finrank k a.rep ^ 2 = Nat.card G := by
  have hF : AdmitsFusion k (FDRep k G) := fdRep_isFusion k G
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := (FDRep k G))
  have hsplit : ∀ X : FDRep k G, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := by
    intro X hX f
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c, hc.symm⟩
  have key := finrank_hom_eq_sum_simpleClass k hsplit
    (FDRep.of (Representation.leftRegular k G)) (FDRep.of (Representation.leftRegular k G))
  rw [fdRep_finrank_regular_hom, fdRep_finrank_regular] at key
  rw [key]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fdRep_finrank_regular_hom,
    finrank_hom_symm_of_split k hsplit a.rep (FDRep.of (Representation.leftRegular k G)),
    fdRep_finrank_regular_hom, sq]

end Regular

end CatLib.TensorCategory
