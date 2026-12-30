/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:16:18 +08:00
-/
module

public import CatLib.TensorCategory.Center.CanonicalDescent
public import CatLib.FusionCategory.Center.CanonicalPreservation
public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.TensorCategory.Crossed.TwistedLocalTransport
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Descent of a braided equivalence preserving the canonical algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits MonoidallyIsomorphic
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

section Square
variable {X Y W : Type*} [Category* X] [Category* Y] [Category* W]
  [MonoidalCategory X] [MonoidalCategory Y] [MonoidalCategory W]
  (E : X ⥤ X) (U : X ⥤ Y) (J : X ⥤ W) (K : Y ⥤ W) (D : W ⥤ W)
  [E.Monoidal] [U.Monoidal] [J.Monoidal] [K.Monoidal] [D.Monoidal] [K.IsEquivalence]

theorem descend_square (i : MonoidallyIsomorphic J (U ⋙ K))
    (j : MonoidallyIsomorphic (E ⋙ J) (J ⋙ D)) :
    letI : K.asEquivalence.functor.Monoidal := (inferInstance : K.Monoidal)
    letI := K.asEquivalence.inverseMonoidal
    MonoidallyIsomorphic (E ⋙ U) (U ⋙ (K ⋙ D) ⋙ K.asEquivalence.inverse) := by
  exact descend_between E U U K K D J J i i j

end Square
end CatLib.FusionCenter

namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] centerRigid
variable {k : Type*} [Field k] [IsAlgClosed k] {B C : Type*} [Category* B] [Category* C]
  [FiniteTensorCategory k B] [FiniteTensorCategory k C]
  {I : B ⥤ Center B} (a : Center.forget B ⊣ I)
  (E : LinearBraidedEquivalence k (Center B) (Center C))
  {J : C ⥤ Center C} (b : Center.forget C ⊣ J)

/-- A prescribed braided equivalence between centers descends to a
tensor equivalence precisely when it identifies the canonical algebras.
Any choices of right adjoints to the forgetful functors may be used. -/
theorem induction_image :
    Nonempty (transportedAlgebra a E ≅ TensorFunctor.inducedUnitAlgebra b) ↔
    ∃ (P : B ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Additive) (_ : P.Linear k),
      E.Isomorphic (linearMapEquivalence P) := by
  constructor
  · rintro ⟨i⟩
    let : IsIso i.hom.hom := (Mon.forget _).map_isIso i.hom
    exact induced_of_canonical_embedding a E b i.hom
  rintro ⟨P,mon,eqv,add,lin,⟨i,t⟩⟩
  exact ⟨(Functor.mapMonNatIso i).app (TensorFunctor.inducedUnitAlgebra a) ≪≫
    canonicalIsoOfAdjunction P a b⟩

end CatLib.CentralEnd

namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {B C : Type*} [Category* B] [Category* C]
  [FusionCategory k B] [FusionCategory k C]
attribute [local instance] centerRigid

/-- Descent gives a tensor equivalence comparing the underlying forgetful functors. -/
theorem descend_of_algebra (E : LinearBraidedEquivalence k (Center B) (Center C))
    (i : transportedAlgebra E ≅ canonicalAlgebra k C) :
    ∃ (P : B ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Linear k),
      MonoidallyIsomorphic (E.equiv.functor ⋙ Center.forget C) (Center.forget B ⋙ P) := by
  obtain ⟨P,m,e,l,t,h⟩ :=
    (CentralEnd.induction_image (FusionCategory.centralInductionAdjunction k B) E
      (FusionCategory.centralInductionAdjunction k C)).mp ⟨i⟩
  exact ⟨P,m,e,t,(isInduced_iff E P).mp h⟩

end CatLib.FusionCenter
