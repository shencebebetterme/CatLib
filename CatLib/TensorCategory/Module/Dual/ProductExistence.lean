/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Existence
public import CatLib.CategoryTheory.Semisimple.Exact
/-
Existence of the Deligne tensor product of two finite tensor categories as a finite tensor
category: in general given the rigidity of the product, and for semisimple categories over a
perfect field.
-/
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.TensorCategory.Module.Dual.DeligneSemisimple
public import CatLib.TensorCategory.Module.Dual.ProductMonoidal
public import CatLib.TensorCategory.ExactPairingRetract
public import CatLib.TensorCategory.TC.Product

@[expose] public section
open CatLib
/-! # Products of finite tensor categories -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The componentwise exact pairing of a product of two monoidal categories. -/
theorem nonempty_exactPairing_prod {D : Type*} [Category D] [MonoidalCategory D] (X X' : C)
    (Y Y' : D) [ExactPairing X X'] [ExactPairing Y Y'] :
    Nonempty (ExactPairing (C := C × D) (X, Y) (X', Y')) :=
  ⟨{  coevaluation' := Prod.mkHom (η_ X X') (η_ Y Y')
      evaluation' := Prod.mkHom (ε_ X X') (ε_ Y Y')
      coevaluation_evaluation' :=
        Prod.ext (ExactPairing.coevaluation_evaluation X X')
          (ExactPairing.coevaluation_evaluation Y Y')
      evaluation_coevaluation' :=
        Prod.ext (ExactPairing.evaluation_coevaluation X X')
          (ExactPairing.evaluation_coevaluation Y Y') }⟩

variable [IsIdempotentComplete C]

end CategoryTheory

namespace CatLib.TensorCategory

variable {k : Type w} [Field k]

section Deligne

variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [AdmitsFiniteAbelian k C]
  [MonoidalCategory C]
variable {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [AdmitsFiniteAbelian k D]
  [MonoidalCategory D]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
variable {T : C ⥤ D ⥤ P}

end Deligne

namespace FinTensorCat

variable (C D : FinTensorCat.{w, v, v + 1} k)

/-- Two finite tensor categories `C` and `D` have a product, a finite tensor category
presented as their Deligne tensor product, as soon as a Deligne tensor product of the
underlying linear categories is rigid for the monoidal structures that make the universal
functor monoidal and the tensor product right exact and linear in each variable. -/
theorem exists_product_of_rigid
    (hr : ∀ (P : Type (v + 1)) [Category.{v} P] [Preadditive P] [Linear k P]
      [MonoidalCategory P] (T : C.carrier ⥤ D.carrier ⥤ P) [(Functor.uncurry.obj T).Monoidal],
      IsDeligneTensorProduct k T → IsRightExactBilinear k (curriedTensor P) →
        Nonempty (RigidCategory P)) :
    ∃ E : FinTensorCat.{w, v, v + 1} k, Nonempty (Product C D E) := by
  obtain ⟨P, _, _, _, T, -, hT⟩ :=
    AdmitsFiniteAbelian.exists_isDeligneTensorProduct k C.carrier D.carrier
  obtain ⟨_, _, hP⟩ := hT.exists_monoidalCategory C.tensor_bilinear D.tensor_bilinear
  refine ⟨{ carrier := P
            isFiniteAbelian := hT.isFiniteAbelian
            tensor_bilinear := hP
            rigid := hr P T hT hP }, ⟨{ functor := Functor.uncurry.obj T
                                        isDeligneTensorProduct := ?_ }⟩⟩
  rw [Functor.curry_obj_uncurry_obj]
  exact hT

variable {C D}

variable (C D)

end FinTensorCat

end CatLib.TensorCategory
