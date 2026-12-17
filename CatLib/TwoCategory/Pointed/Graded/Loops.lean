/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:56:31 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Graded.Simple

/-! # Endomorphisms of simple graded 2-vector spaces

Only the occupied degree contributes to the endomorphism category of
a simple. Its matrix has a single entry, giving a linear equivalence
with finite-dimensional vector spaces. The equivalence here concerns
linear categories, without monoidal comparison data.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.GradedTwoVect
open CategoryTheory
universe u w
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type w} [Finite G]
  (X : GradedTwoVect k G) (hX : SimpleObject X)

include hX in
/-- The loop category of a simple object has one simple class. -/
theorem loop_rank : Nat.card (SimpleClass (X ⟶ X)) = 1 := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨g, e⟩ := (simple_iff_delta X).mp hX
  rw [rank_hom, ← (equivalent_iff _ _).mp e]
  simp

/-- The matrix model in the original field universe is equivalent
to the ordinary category of finite-dimensional vector spaces. -/
def loopMatrix (h : SimpleObject X) :
    Bicategory.Equivalence (TwoVect.graded k (Σ i, block X X (order G i))) (TwoVect.vect k) := by
  apply Nonempty.some
  rw [TwoVect.equivalent_iff_rank_eq, TwoVect.rank_graded, TwoVect.rank_vect,
    ← Nat.card_congr (simpleCells X X)]
  exact loop_rank X h

/-- A linear equivalence for the endomorphism category of any simple object. -/
def loopEquivalence (h : SimpleObject X) : (X ⟶ X) ≌ FGModuleCat.{u} k :=
  (matrixEquivalence X X).trans (TwoVect.underlyingEquivalence (loopMatrix X h))

instance loopEquivalenceAdditive :
    (loopEquivalence X hX).functor.Additive where
  map_add {F H a b} := by
    let K : GradedVec k (Σ i, block X X (order G i)) ⥤ FGModuleCat.{u} k :=
      (loopMatrix X hX).hom.obj
    let : K.Additive := TwoVect.additive (loopMatrix X hX).hom
    exact congrArg (fun z => K.map z)
      ((matrixEquivalence X X).functor.map_add (f := a) (g := b)) |>.trans K.map_add

instance loopEquivalenceLinear :
    (loopEquivalence X hX).functor.Linear k where
  map_smul a r := by
    let K : GradedVec k (Σ i, block X X (order G i)) ⥤ FGModuleCat.{u} k :=
      (loopMatrix X hX).hom.obj
    let : K.Additive := TwoVect.additive (loopMatrix X hX).hom
    let : K.Linear k := TwoVect.functorLinear (loopMatrix X hX).hom
    exact congrArg (fun z => K.map z)
      ((matrixEquivalence X X).functor.map_smul r a) |>.trans (K.map_smul r _)

/-- Every graded linear functor between different simple degrees vanishes. -/
theorem isZero_of_ne {a b : G} (e : a ≠ b) (F : delta k a ⟶ delta k b) :
    Limits.IsZero F := by
  by_contra h
  exact e ((linked_delta_iff k a b).mp ⟨F, h⟩)

end CatLib.TwoCategory.GradedTwoVect
