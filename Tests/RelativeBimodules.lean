/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:18:59 +08:00
-/
import CatLib.TwoCategory.Modules.Relative
import CatLib.Models.FiniteVectorSpaces.Fusion

/-! Client tests for the relative Deligne tensor on finite semisimple bimodules. -/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory CatLib.FiniteSemisimpleBimoduleCategory

namespace RelativeBimoduleTests
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]

local notation "T" => Bimodules.tensor k C
local notation "I" => Bimodules.unit k C
local notation "U" => free k C

example : Bicategory.Strict (Bimodules k C) := inferInstance

example : MonoidalBicategory (Bimodules k C) := Bimodules.monoidal k C

example : (Bimodules.monoidal k C).unit = regular k C := rfl

example (M N : Bimodules k C) :
    (Bimodules.monoidal k C).obj M N = M.relativeProduct N := rfl

example (M N P Q R : Bimodules k C) :
    (Bimodules.cells k C).pasteFirst M N P Q R = (Bimodules.cells k C).pasteLast M N P Q R :=
  (Bimodules.monoidal k C).pentagonCoherence M N P Q R

example (M N : Bimodules k C) :
    (T).map (𝟙 (M,N)) ≅ 𝟙 (M.relativeProduct N) :=
  (T).mapId (M,N)

example (M N P : Bimodules k C) :
    (Bimodules.associator k C).app ((M,N),P) = (M.relativeAssociator N P).hom := rfl

example (M : Bimodules k C) :
    (Bimodules.leftUnitor k C).app M = M.relativeLeftUnitor.hom := rfl

example (M : Bimodules k C) :
    (Bimodules.rightUnitor k C).app M = M.relativeRightUnitor.hom := rfl

example : (Bimodules.leftUnitor k C).app (I) ≅ (Bimodules.rightUnitor k C).app (I) :=
  relativeUnitorComparison k C

section Naturality
variable {k C} {M M' N N' P P' Q Q' : Bimodules k C}
    (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P') (K : Q ⟶ Q')

example : pentagonatorAtSource F G H K = pentagonatorAtTarget F G H K :=
  relativePentagonator_naturality F G H K

example : leftTriangleAtSource F G = leftTriangleAtTarget F G :=
  relativeLeftTriangle_naturality F G

example : triangleAtSource F G = triangleAtTarget F G :=
  relativeTriangle_naturality F G

example : rightTriangleAtSource F G = rightTriangleAtTarget F G :=
  relativeRightTriangle_naturality F G
end Naturality

section HigherCoherence
open MarkedFamily
variable {k C} (M N P Q S : Bimodules k C)

example :
    let W := (((M.carrier × N.carrier) × P.carrier) × Q.carrier) × S.carrier
    let a : MarkedFamily k W C C := ⟨M, fun i => i.1.1.1.1⟩
    let b : MarkedFamily k W C C := ⟨N, fun i => i.1.1.1.2⟩
    let c : MarkedFamily k W C C := ⟨P, fun i => i.1.1.2⟩
    let d : MarkedFamily k W C C := ⟨Q, fun i => i.1.2⟩
    let e : MarkedFamily k W C C := ⟨S, fun i => i.2⟩
    (a.pasteFirst b c d e).iso = (a.pasteLast b c d e).iso :=
  M.relativePentagonCoherence N P Q S

example :
    let W := (M.carrier × N.carrier) × P.carrier
    let a : MarkedFamily k W C C := ⟨M, fun i => i.1.1⟩
    let b : MarkedFamily k W C C := ⟨N, fun i => i.1.2⟩
    let c : MarkedFamily k W C C := ⟨P, fun i => i.2⟩
    (Cell.secondDirect a b c).iso = (Cell.secondViaPentagon a b c).iso ∧
      (Cell.thirdDirect a b c).iso = (Cell.thirdViaPentagon a b c).iso :=
  ⟨M.relativeSecondUnitCoherence N P, M.relativeThirdUnitCoherence N P⟩
end HigherCoherence

example : (freeAction k C).Monoidal := inferInstance
example : (freeAction k C).Linear k := inferInstance

example (X Y : C) (s : (freeAction k C).obj X ⟶ (freeAction k C).obj Y) :
    ∃! f : X ⟶ Y, (freeAction k C).map f = s := by
  let h := freeActionFullyFaithful k C
  exact ⟨h.preimage s, h.map_preimage s, fun f e =>
    (h.preimage_map f).symm.trans (congrArg h.preimage e)⟩

example (F : (I) ⟶ (I)) (v : F ⟶ 𝟙 (I)) (h : v ≠ 0) :
    ∃ u : 𝟙 (I) ⟶ F, u ≫ v = 𝟙 (𝟙 (I)) :=
  split_to_regular_id k C v h

-- The two methods of deleting a pair of regular factors agree at the free bimodule.
open MarkedFamily in
example :
    let a : MarkedFamily k (U).carrier C C := ⟨(U), id⟩
    (Cell.leftDoubleUnit a).iso = (Cell.leftDoubleUnitViaMiddle a).iso :=
  relativeLeftDoubleUnitCoherence (U)

open MarkedFamily in
example :
    let a : MarkedFamily k (U).carrier C C := ⟨(U), id⟩
    (Cell.rightDoubleUnit a).iso = (Cell.rightDoubleUnitViaMiddle a).iso :=
  relativeRightDoubleUnitCoherence (U)

section VectorSpaces
open MonoidalCategory
private abbrev Vect := FGModuleCat.{u} k
local notation "V" => Vect k
local notation "R" => Bimodules.unit k (V)

-- Both unitors on the regular vector-space bimodule compute the usual tensor.
example (X Y : V) :
    ((Bimodules.leftUnitor k (V)).app (R)).obj.toFunctor.obj
      (exterior (R) (R) X Y) ≅ (X ⊗ Y : V) :=
  (R).relativeLeftUnitor_pure X Y

example (X Y : V) :
    ((Bimodules.rightUnitor k (V)).app (R)).obj.toFunctor.obj
      (exterior (R) (R) X Y) ≅ (X ⊗ Y : V) :=
  (R).relativeRightUnitor_pure X Y

example (X Y Z : V) :
    ((Bimodules.associator k (V)).app (((R),(R)),(R))).obj.toFunctor.obj
      (exterior ((R).relativeProduct (R)) (R) (exterior (R) (R) X Y) Z) ≅
    exterior (R) ((R).relativeProduct (R)) X (exterior (R) (R) Y Z) :=
  (R).relativeAssociator_pure (R) (R) X Y Z
end VectorSpaces

end RelativeBimoduleTests

#print axioms Bimodules.monoidal
#print axioms Bimodules.tensor
#print axioms Bimodules.unit
#print axioms Bimodules.associator
#print axioms Bimodules.leftUnitor
#print axioms Bimodules.rightUnitor
#print axioms relativePentagonator_naturality
#print axioms relativeLeftTriangle_naturality
#print axioms relativeTriangle_naturality
#print axioms relativeRightTriangle_naturality
#print axioms relativePentagonCoherence
#print axioms relativeSecondUnitCoherence
#print axioms relativeThirdUnitCoherence
#print axioms relativeUnitorComparison
#print axioms relativeLeftDoubleUnitCoherence
#print axioms relativeRightDoubleUnitCoherence
#print axioms freeAction
#print axioms freeActionFullyFaithful
#print axioms split_to_regular_id
