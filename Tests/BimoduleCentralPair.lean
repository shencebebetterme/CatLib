/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:35:10 +08:00
-/
import CatLib.FusionCategory.Morita.DiagrammaticCenter

noncomputable section
open CatLib CategoryTheory MonoidalCategory MonoidalOpposite Limits
open CatLib.FiniteSemisimpleBimoduleCategory

universe u v w
variable {k : Type*} [Field k] {C : Type u} {D : Type v}
    [Category.{w} C] [Category.{w} D] [MultifusionCategory k C] [MultifusionCategory k D]
    (M N : FiniteSemisimpleBimoduleCategory.{w,w} k C D)

example (Z : Center C) (W : Center D) (m : M.carrier) :
    ((M.centerPair.obj (Z,W)).1.unmop.toFunctor.obj m) =
      (MonoidalLeftAction.actionLeft M.carrier Z.1).obj
        ((MonoidalRightAction.actionRight M.carrier W.1).obj m) := rfl

example : letI := reverseBraiding (Center C)
          TensorCategory.IsProdBraided M.centerPair :=
  M.centerPair_braided

example (T : BimoduleFunctor C D M.carrier N.carrier) [T.toFunctor.IsEquivalence] :
    MonoidallyIsomorphic N.centerPair
      (M.centerPair ⋙ FusionCenter.mapEquivalence (reversedEquivalence T.conjugation).functor) :=
  centerPair_compare T

attribute [local instance] linearModule rightAdd oppositeEnd_monoidalPreadditive
  oppositeEnd_monoidalLinear

variable [IsAlgClosed k] [CharZero k]

example : AdmitsMultifusion k (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ :=
  M.multifusion_oppositeEnd

example (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (m : M.carrier) (nz : ¬ IsZero m) :
    TensorCategory.IsDeligneProduct k M.centerPair :=
  M.centerPair_closed hc hd m nz

#print axioms centerPair_braided
#print axioms centerPair_compare
#print axioms centerPair_closed
#print axioms exists_envelopingDual
#print axioms CatLib.BimoduleCategory.split

attribute [local instance] end_monoidalPreadditive end_monoidalLinear

example : letI := reverseBraiding (Center D)
          TensorCategory.IsProdBraided M.diagrammaticPair :=
  M.diagrammaticPair_braided

example (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (m : M.carrier) (nz : ¬ IsZero m) :
    AdmitsMultifusion k (BimoduleFunctor C D M.carrier M.carrier) ∧
      TensorCategory.IsDeligneProduct k M.diagrammaticPair :=
  ⟨M.multifusion_end, M.diagrammaticPair_closed hc hd m nz⟩

example (T : BimoduleFunctor C D M.carrier N.carrier) [T.toFunctor.IsEquivalence] :
    MonoidallyIsomorphic N.diagrammaticPair
      (M.diagrammaticPair ⋙ FusionCenter.mapEquivalence T.conjugation.functor) :=
  diagrammaticPair_compare T

#print axioms diagrammaticPair_braided
#print axioms diagrammaticPair_compare
#print axioms diagrammaticPair_closed
