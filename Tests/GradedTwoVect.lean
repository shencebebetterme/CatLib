/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:57:26 +08:00
-/
import CatLib.TwoCategory.Pointed.Graded.Exact
import CatLib.TwoCategory.Pointed.Graded.Loops
import CatLib.TwoCategory.Pointed.Graded.Rules
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Finite

/-! Client tests for finite graded 2-vector spaces and graded convolution. -/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory GradedTwoVect

namespace GradedTwoVectTests
universe u w
variable (k : Type u) [Field k] [IsAlgClosed k] (G : Type w) [Group G] [Finite G]

omit [IsAlgClosed k] [Group G] [Finite G] in
example (D : Fin 0 → GradedTwoVect k G) (g : G) :
    rank (GradedTwoVect.sum D) g = 0 := by simp

example : Bicategory.Strict (GradedTwoVect k G) := inferInstance
example : LocallyFiniteSemisimple k (GradedTwoVect k G) := inferInstance
example : HasAdjoints (GradedTwoVect k G) := inferInstance
example : HasSimpleDecompositions (GradedTwoVect k G) := hasSimpleDecompositions k G
example : FiniteSimpleObjects (GradedTwoVect k G) := finiteSimpleObjects k G
example : G ≃ Components k (GradedTwoVect k G) := components k G
example : FiniteSemisimple k (GradedTwoVect k G) ↔ FiniteSemisimple k (TwoVect.{u,u+1} k) :=
  finiteSemisimple_iff k G
example : Generates (regular k G) := regular_generates k G

example (a : G) :
    (delta k a ⟶ delta k a) ≌ FGModuleCat.{u} k :=
  loopEquivalence _ (simple_delta k a)

example (a b : G) : Bicategory.Equivalence
    (convolution (delta k a) (delta k b)) (delta k (a * b)) := convolution_delta k a b

example (X Y A B : GradedTwoVect k G) :
    RightExactBilinearFunctor k (X ⟶ A) (Y ⟶ B) (convolution X Y ⟶ convolution A B) :=
  convolutionBilinear X Y A B

example (X Y A B : GradedTwoVect k G) (F : X ⟶ A) (H : Y ⟶ B) :
    convolution X Y ⟶ convolution A B := convolutionHom F H

abbrev C₂ := Multiplicative (ZMod 2)
abbrev V₄ := C₂ × C₂
abbrev S₃ := Equiv.Perm (Fin 3)

/-- Convolution of the parity profile `(2, 3)` with itself gives `(13, 12)`. -/
def parityProfile (a : C₂) : ℕ := if a = 1 then 2 else 3

omit [IsAlgClosed k] in
example : rank (convolution (ofRank k parityProfile) (ofRank k parityProfile)) 1 = 13 := by
  rw [rank_convolution, rank_ofRank]
  decide

omit [IsAlgClosed k] in
example : rank (convolution (ofRank k parityProfile) (ofRank k parityProfile))
    (Multiplicative.ofAdd 1) = 12 := by
  rw [rank_convolution, rank_ofRank]
  decide

example : Nat.card (Components k (GradedTwoVect k V₄)) = 4 := by
  rw [← Nat.card_congr (components k V₄), Nat.card_eq_fintype_card]
  decide

example : ¬ Nonempty (Bicategory.Equivalence
    (convolution (delta k (Equiv.swap (0 : Fin 3) 1)) (delta k (Equiv.swap 1 2)))
    (convolution (delta k (Equiv.swap (1 : Fin 3) 2)) (delta k (Equiv.swap 0 1)))) := by
  let a : S₃ := Equiv.swap 0 1
  let b : S₃ := Equiv.swap 1 2
  rintro ⟨e⟩
  have h : a * b = b * a := (delta_equivalent_iff k _ _).mp
    ⟨chain (reverse (convolution_delta k a b)) (chain e (convolution_delta k b a))⟩
  have t := congrArg (fun f : S₃ => f 0) h
  have hn : (a * b) 0 ≠ (b * a) 0 := by decide
  exact hn t

end GradedTwoVectTests

#print axioms GradedTwoVect.bicategory
#print axioms GradedTwoVect.locallyLinear
#print axioms GradedTwoVect.hasAdjoints
#print axioms GradedTwoVect.matrixEquivalence
#print axioms GradedTwoVect.locallyFiniteSemisimple
#print axioms GradedTwoVect.equivalent_iff
#print axioms GradedTwoVect.rank_hom
#print axioms GradedTwoVect.directSum
#print axioms GradedTwoVect.hasFiniteSums
#print axioms GradedTwoVect.decomposition
#print axioms GradedTwoVect.components
#print axioms GradedTwoVect.loopEquivalence
#print axioms GradedTwoVect.loopEquivalenceLinear
#print axioms GradedTwoVect.isZero_of_ne
#print axioms GradedTwoVect.splitting_iff
#print axioms GradedTwoVect.finiteSemisimple_iff
#print axioms GradedTwoVect.generates_iff
#print axioms GradedTwoVect.reindexEquivalence
#print axioms GradedTwoVect.conjugate_mul
#print axioms GradedTwoVect.pieceDeligne
#print axioms GradedTwoVect.fibreDirectSum
#print axioms GradedTwoVect.convolution_delta
#print axioms GradedTwoVect.convolutionAssoc
#print axioms GradedTwoVect.totalRank_convolution
#print axioms GradedTwoVect.reverseConvolution
#print axioms GradedTwoVect.rank_pairing
#print axioms GradedTwoVect.support_convolution
#print axioms GradedTwoVect.simple_iff_invertible
#print axioms GradedTwoVect.simple_inverse
#print axioms GradedTwoVect.sumRight
#print axioms GradedTwoVect.sumLeft
#print axioms TwoVect.tensorFunctor_naturality
#print axioms GradedTwoVect.convolutionFunctor
#print axioms GradedTwoVect.convolutionMap_projection
#print axioms GradedTwoVect.convolutionIdentity
#print axioms GradedTwoVect.convolutionComposite
#print axioms GradedTwoVect.convolutionBilinear
#print axioms GradedTwoVect.exactLeft
#print axioms GradedTwoVect.exactRight
