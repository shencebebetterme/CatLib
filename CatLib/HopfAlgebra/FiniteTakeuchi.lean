/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:31:32 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BasicFiber
public import CatLib.CategoryTheory.Abelian.Filtrations
public import CatLib.HopfAlgebra.PointedCoend
public import CatLib.HopfAlgebra.BasicDual
public import CatLib.HopfAlgebra.FiniteCoend

/-! # A basic algebra for a finite split abelian category

This proves existence in the finite case of EGNO 1.9.15. It also identifies
Definitions 1.8.5 and 1.8.6. No splitness is needed for that identification.
A basic algebra is exhibited by its finite dimension and the commutativity
of its quotient by the Jacobson radical, as in Remark 1.9.14.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MatrixCoefficient
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u v

section
variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A]

/-- This is the restriction of scalars in the definition of an algebra presentation. -/
abbrev moduleFiber := forget₂ (FGModuleCat.{u} A) (ModuleCat A) ⋙
  ModuleCat.restrictScalars (algebraMap k A)

instance moduleFiber_linear : (moduleFiber k A).Linear k where
  map_smul _ _ := rfl

/-- Finite-dimensional algebras have finite abelian module categories.
Use the pairing of A with its linear dual to reuse the rational module proof. -/
theorem finiteAbelian_fgModuleCat [FiniteDimensional k A] :
    letI := IsNoetherianRing.of_finite k A
    FiniteAbelianCategory k (FGModuleCat.{u} A) := by
  let := IsNoetherianRing.of_finite k A
  let e := Module.evalEquiv k A
  let H : (ModuleCat.isFG A).FullSubcategory ≌ (finiteRational e).FullSubcategory :=
    { functor := ObjectProperty.ιOfLE (finiteRational.eq_isFG e).ge
      inverse := ObjectProperty.ιOfLE (finiteRational.eq_isFG e).le
      unitIso := Iso.refl _
      counitIso := Iso.refl _ }
  have : H.functor.Linear k := ⟨fun _ _ => rfl⟩
  exact FiniteAbelianCategory.ofLinearEquivalence k H

end

theorem HasFiniteAlgebraPresentation.finiteAbelian {k : Type u} [Field k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] (h : HasFiniteAlgebraPresentation k C) :
    FiniteAbelianCategory k C := by
  obtain ⟨A, r, a, fd, E, hE⟩ := h
  have := IsNoetherianRing.of_finite k A
  have := finiteAbelian_fgModuleCat k A
  have : E.functor.Linear k := by
    constructor
    intro X Y f t
    apply (moduleFiber k A).map_injective
    rw [(moduleFiber k A).map_smul]
    have : (E.functor ⋙ moduleFiber k A).Linear k := hE
    exact (E.functor ⋙ moduleFiber k A).map_smul t f
  exact FiniteAbelianCategory.ofLinearEquivalence k E

namespace FiniteAbelianCategory
variable (k : Type u) [Field k] (C : Type v) [Category.{u} C] [Abelian C]
  [Linear k C] [FiniteAbelianCategory k C]

local notation "F" => basicFiber k C

/-- The dual of the reconstructed coalgebra for the sum of the simple covers. -/
abbrev basicAlgebra : Type u :=
  letI := essentiallySmall k C
  letI := MatrixCoefficient.hasCoend (F)
  WithConv (Coend (F) →ₗ[k] k)

instance basicAlgebra_finite : FiniteDimensional k (basicAlgebra k C) := by
  let := essentiallySmall k C
  let := MatrixCoefficient.hasCoend (F)
  have := coend_finiteDimensional (F)
  exact FiniteDimensional.of_injective (WithConv.linearEquiv k (Coend (F) →ₗ[k] k)).toLinearMap
    (WithConv.linearEquiv k (Coend (F) →ₗ[k] k)).injective

/-- Splitness is used here, exactly to make simple fibers one-dimensional. -/
theorem basicCoend_pointed (hs : IsSplit k C) :
    letI := essentiallySmall k C
    letI := MatrixCoefficient.hasCoend (F)
    IsPointedCoalgebra k (Coend (F)) := by
  let := essentiallySmall k C
  exact isPointedCoalgebra_of_finrank_simple (F) (finrank_basicFiber_obj_simple k hs)

theorem basicAlgebra_commutative_mod_jacobson (hs : IsSplit k C) :
    IsMulCommutative (basicAlgebra k C ⧸ Ring.jacobson (basicAlgebra k C)) :=
  IsPointedCoalgebra.commutative_mod_jacobson (basicCoend_pointed k C hs)

/-- The equivalence sends X to the maps from the sum of the simple covers. -/
def basicEquivalence : C ≌ FGModuleCat.{u} (basicAlgebra k C) := by
  let := essentiallySmall k C
  exact dualModuleEquivalence (F)

instance basicEquivalence_linear : (basicEquivalence k C).functor.Linear k := by
  let := essentiallySmall k C
  let := MatrixCoefficient.hasCoend (F)
  have := coend_finiteDimensional (F)
  exact inferInstanceAs (((comparison (F)) ⋙
    (FiniteRightComodule.dualEquivalence k (Coend (F))).functor).Linear k)

theorem hasFiniteAlgebraPresentation : HasFiniteAlgebraPresentation k C :=
  ⟨basicAlgebra k C, inferInstance, inferInstance, inferInstance, basicEquivalence k C,
    inferInstanceAs (((basicEquivalence k C).functor ⋙ moduleFiber k (basicAlgebra k C)).Linear k)⟩

end FiniteAbelianCategory

/-- EGNO 1.8.5–6. The intrinsic conditions and the algebra presentation agree. -/
theorem finiteAbelianCategory_iff_hasFiniteAlgebraPresentation
    (k : Type u) [Field k] (C : Type v) [Category.{u} C] [Abelian C] [Linear k C] :
    FiniteAbelianCategory k C ↔ HasFiniteAlgebraPresentation k C :=
  ⟨fun _ => FiniteAbelianCategory.hasFiniteAlgebraPresentation k C,
    HasFiniteAlgebraPresentation.finiteAbelian⟩

end CatLib
