/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:16:18 +08:00
-/
module

public import CatLib.FusionCategory.Center.FreeInduction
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
  let : K.asEquivalence.functor.Monoidal := (inferInstance : K.Monoidal)
  let := K.asEquivalence.inverseMonoidal
  have p : MonoidallyIsomorphic (𝟭 Y) (K ⋙ K.asEquivalence.inverse) :=
    MonoidallyIsomorphic.unit K.asEquivalence
  have t := (assoc E U K).trans ((i.symm.whiskerLeft E).trans (j.trans
    ((i.whiskerRight D).trans (assoc U K D))))
  exact (MonoidallyIsomorphic.rightUnitor _).symm.trans ((p.whiskerLeft _).trans
    ((assoc _ _ _).symm.trans ((t.whiskerRight _).trans (assoc _ _ _))))

end Square

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C]
attribute [local instance] centerRigid FusionCategory.center

/-- A braided autoequivalence of the center fixing the canonical algebra
lies over a linear tensor autoequivalence of the base category. -/
theorem descend_of_algebra (E : LinearBraidedEquivalence k (Center C) (Center C))
    (i : transportedAlgebra E ≅ canonicalAlgebra k C) :
    ∃ (P : C ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Linear k),
      MonoidallyIsomorphic (E.equiv.functor ⋙ Center.forget C) (Center.forget C ⋙ P) := by
  let a := FusionCategory.centralInductionAdjunction k C
  let L := canonicalAlgebra k C
  let K := inducedModules a
  let J := (rightModuleMonad L.X).free
  let H := E.reverse
  let := reverseBraiding (Center C)
  let : IsCommMonObj L.X := inducedUnit_commutative_reverse a
  let : CentralMonObj L.X := RightModules.braidedCentralMonObj L
  let d := GaloisAlgebra.braidedBaseChange (F := H.equiv.functor) (A := L) (B := L) i.symm
  let q : K ≅ (canonicalAlgebraModules k C).toFunctor := inducedModulesIso a
  let : K.IsEquivalence := Functor.isEquivalence_of_iso q.symm
  let : K.Additive := Functor.additive_of_preserves_binary_products _
  let : K.Linear k := Functor.linear_of_iso k q.symm
  let : K.asEquivalence.functor.Additive := (inferInstance : K.Additive)
  let : K.asEquivalence.functor.Linear k := (inferInstance : K.Linear k)
  let km : K.Monoidal := inducedModulesMonoidal a
  let : K.asEquivalence.functor.Monoidal := km
  let := K.asEquivalence.inverseMonoidal
  refine ⟨(K ⋙ d.functor) ⋙ K.asEquivalence.inverse,inferInstance,inferInstance,inferInstance,?_⟩
  exact descend_square H.equiv.functor (Center.forget C) J K d.functor
    ⟨freeInduction a,freeInduction_monoidal a⟩ ⟨d.freeComparison,d.freeComparison_monoidal⟩

end CatLib.FusionCenter
