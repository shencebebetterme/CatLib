/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:33:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleFunctors

/-! # Equivalences of bimodule categories

An equivalence of bimodule categories consists of bimodule functors in
both directions whose composites are equivariantly isomorphic to the
identities. The two comparison isomorphisms respect both actions.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
variable (C D M N : Type*) [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalRightAction D M] [MonoidalRightAction D N] [BimoduleCategory C D M] [BimoduleCategory C D N]

/-- An equivalence `M ≃ N` with bimodule unit `Id_M ≅ G F` and counit `F G ≅ Id_N`. -/
structure BimoduleCategoryEquivalence where
  functor : BimoduleFunctor C D M N
  inverse : BimoduleFunctor C D N M
  unitIso : BimoduleFunctor.id C D M ≅ functor.comp inverse
  counitIso : inverse.comp functor ≅ BimoduleFunctor.id C D N

namespace BimoduleCategoryEquivalence
variable {C D M N}
open BimoduleFunctor

/-- Forgetting the two actions yields an equivalence with the same functors. -/
def toEquivalence (e : BimoduleCategoryEquivalence C D M N) : M ≌ N :=
  CategoryTheory.Equivalence.mk e.functor.toFunctor e.inverse.toFunctor
    (forget.mapIso e.unitIso) (forget.mapIso e.counitIso)

def refl (C D M) [Category* C] [Category* D] [Category* M] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M] : BimoduleCategoryEquivalence C D M M :=
  ⟨id C D M, id C D M, (BimoduleFunctor.leftUnitor _).symm, BimoduleFunctor.leftUnitor _⟩

def symm (e : BimoduleCategoryEquivalence C D M N) : BimoduleCategoryEquivalence C D N M :=
  ⟨e.inverse, e.functor, e.counitIso.symm, e.unitIso.symm⟩

variable {T W : Type*} [Category* T] [Category* W] [MonoidalLeftAction C T] [MonoidalLeftAction C W]
  [MonoidalRightAction D T] [MonoidalRightAction D W] [BimoduleCategory C D T] [BimoduleCategory C D W]

/-- Insert an equivariantly trivial composite between two bimodule functors. -/
def insertPair (F : BimoduleFunctor C D M N) (G : BimoduleFunctor C D N T)
    (P : BimoduleFunctor C D N W) (Q : BimoduleFunctor C D W N) (a : id C D N ≅ P.comp Q) :
    F.comp G ≅ (F.comp P).comp (Q.comp G) :=
  (postcompose G).mapIso ((BimoduleFunctor.rightUnitor F).symm ≪≫ (precompose F).mapIso a ≪≫ (BimoduleFunctor.associator F P Q).symm) ≪≫
    BimoduleFunctor.associator (F.comp P) Q G

/-- Composition uses the composite inverse in reverse order. Both comparison
isomorphisms are obtained by whiskering equivariant units and counits. -/
def trans (e : BimoduleCategoryEquivalence C D M N) (h : BimoduleCategoryEquivalence C D N T) :
    BimoduleCategoryEquivalence C D M T where
  functor := e.functor.comp h.functor
  inverse := h.inverse.comp e.inverse
  unitIso := e.unitIso ≪≫ insertPair _ _ h.functor h.inverse h.unitIso
  counitIso := (insertPair h.inverse h.functor e.inverse e.functor e.counitIso.symm).symm ≪≫ h.counitIso

end BimoduleCategoryEquivalence
end CatLib
