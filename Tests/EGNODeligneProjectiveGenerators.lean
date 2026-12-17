/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:32:38 +08:00
-/
import CatLib.CategoryTheory.Abelian.DeligneGenerators

/-! A generator test for the Deligne product in EGNO 1.11.2.
In particular the universal property includes non-finite abelian targets. -/

open CategoryTheory Limits CatLib

universe v u
variable {k : Type*} [Field k] {C D E : Type*}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
    [LocallyFinite k C] [LocallyFinite k D] [LocallyFinite k E]
    (J : RightExactBilinearFunctor k C D E) (P : C) (Q : D)
    [Projective P] [Projective Q] [Projective (J.obj.obj (P,Q))]
    (p : IsSeparator P) (q : IsSeparator Q) (s : IsSeparator (J.obj.obj (P,Q)))
    (bij : Function.Bijective (J.mapTensor P P Q Q))

include p q s bij in
example : ∃ T : DeligneTensorProduct.{v,u} k C D E, T.tensor = J :=
  ⟨⟨J, fun A _ _ _ =>
    DeligneTensorProduct.universal_of_projective_generators J P Q p q s bij A⟩, rfl⟩

#print axioms LinearEndAction.tensor
#print axioms LinearEndAction.tensorFunctor
#print axioms LinearEndAction.preservesFiniteColimits
#print axioms LinearEndAction.coefficientIso
#print axioms RightExactBilinearFunctor.existsUnique_natTrans_on_pair
#print axioms DeligneTensorProduct.universal_of_projective_generators
