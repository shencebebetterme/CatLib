/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:10:29 +08:00
-/
import CatLib.TwoCategory.Strictification

/-! # Clients of the bicategorical Yoneda equivalence and strictification -/

open CategoryTheory Bicategory Pseudofunctor StrongTrans Opposite CatLib.TwoCategory
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] (X Y : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w,v})

example (t : yoneda₀ X ⟶ F) :
    (Yoneda.equivalence X F).functor.obj t = (t.app (op X)).toFunctor.obj (𝟙 X) := rfl

example (y : F.obj (op X)) :
    Nonempty ((Yoneda.evaluate X F).obj (Yoneda.represent X F y) ≅ y) :=
  ⟨(Yoneda.counit X F).app y⟩

example (t s : yoneda₀ X ⟶ F) (m n : t ⟶ s)
    (h : (m.as.app (op X)).toNatTrans.app (𝟙 X) = (n.as.app (op X)).toNatTrans.app (𝟙 X)) :
    m = n := (Yoneda.equivalence X F).functor.map_injective h

example : Bicategory.Strict (Strictification B) := inferInstance

example : ((strictification B).functor.mapFunctor X Y).IsEquivalence :=
  (strictification B).isBiequivalence.onHom X Y

example (Z : Strictification B) :
    ∃ x : B, Nonempty (Bicategory.Equivalence ((strictification B).functor.obj x) Z) :=
  (strictification B).isBiequivalence.onObjects Z

#print axioms Yoneda.evaluate
#print axioms Yoneda.representFunctor
#print axioms Yoneda.equivalence
#print axioms Yoneda.locallyEquivalent
#print axioms eq_of_transport
#print axioms strictPseudofunctors
#print axioms Image.factor_isBiequivalence
#print axioms strictification_strict
#print axioms strictification
