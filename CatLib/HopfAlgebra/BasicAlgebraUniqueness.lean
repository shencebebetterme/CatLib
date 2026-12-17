/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:35:01 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BasicFiberUniqueness
public import CatLib.HopfAlgebra.ModuleFiberEnd
public import CatLib.HopfAlgebra.ModuleFiberExact
public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence

/-! # Uniqueness of the basic algebra in EGNO 1.9.15

Recover the algebra from the endomorphisms of its vector-space forgetful
functor. The functors for two basic presentations both take simple objects
to lines, so the comparison is by a natural isomorphism of fiber functors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped ModuleCat

universe u v w
variable {k : Type u} [Field k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {C : Type w} [Category.{v} C]

/-- Identifying the two underlying vector-space functors recovers an algebra
isomorphism, even without finite dimension or an algebraically closed field. -/
def algebraEquivOfFiberIso (E : C ≌ FGModuleCat.{u} A) (L : C ≌ FGModuleCat.{u} B)
    (i : E.functor ⋙ moduleFiber k A ≅ L.functor ⋙ moduleFiber k B) : A ≃ₐ[k] B :=
  (moduleFiberEndAlgEquiv k A).trans <|
    (endAlgEquivOfPrecomp k E (moduleFiber k A)).trans <|
      (endAlgEquivOfIso k i).trans <|
        (endAlgEquivOfPrecomp k L (moduleFiber k B)).symm.trans <|
          (moduleFiberEndAlgEquiv k B).symm

variable [Abelian C] [IsAlgClosed k] [FiniteDimensional k A] [FiniteDimensional k B]

/-- In a basic presentation, the composite fiber functor takes simples to lines. -/
theorem finrank_basicPresentation_simple (E : C ≌ FGModuleCat.{u} A)
    (h : IsMulCommutative (A ⧸ Ring.jacobson A)) (X : C) [Simple X] :
    Module.finrank k ((E.functor ⋙ moduleFiber k A).obj X) = 1 := by
  have := IsNoetherianRing.of_finite k A
  have := simple_obj E.functor X
  exact finrank_moduleFiber_obj_simple k A h _

/-- EGNO 1.9.15, uniqueness of the basic algebra. Every pair of basic
presentations of a k-linear abelian category yields isomorphic algebras. -/
theorem basicAlgebra_unique [Linear k C]
    (E : C ≌ FGModuleCat.{u} A) (L : C ≌ FGModuleCat.{u} B)
    [E.functor.Linear k] [L.functor.Linear k]
    (ha : IsMulCommutative (A ⧸ Ring.jacobson A))
    (hb : IsMulCommutative (B ⧸ Ring.jacobson B)) : Nonempty (A ≃ₐ[k] B) := by
  have := IsNoetherianRing.of_finite k A
  have := IsNoetherianRing.of_finite k B
  have := finiteAbelian_fgModuleCat k A
  have := FiniteAbelianCategory.ofLinearEquivalence k E
  have := Functor.additive_of_preserves_binary_products E.functor
  have := Functor.additive_of_preserves_binary_products L.functor
  have hF (X : C) : FiniteDimensional k ((E.functor ⋙ moduleFiber k A).obj X) :=
    moduleFiber_obj_finite k A _
  have hG (X : C) : FiniteDimensional k ((L.functor ⋙ moduleFiber k B).obj X) :=
    moduleFiber_obj_finite k B _
  obtain ⟨i⟩ := FiniteAbelianCategory.nonempty_iso_of_finrank_simple k
    (E.functor ⋙ moduleFiber k A) (L.functor ⋙ moduleFiber k B) (fun S _ =>
      (finrank_basicPresentation_simple E ha S).trans (finrank_basicPresentation_simple L hb S).symm)
  exact ⟨algebraEquivOfFiberIso E L i⟩

end CatLib
