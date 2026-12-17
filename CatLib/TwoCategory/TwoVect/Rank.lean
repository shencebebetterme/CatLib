/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:06:35 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Matrix
public import CatLib.TwoCategory.TwoVect.Adjoints
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality
public import CatLib.Models.FiniteVectorSpaces.Fusion

/-! # Classification of split 2-vector spaces

The rank is a complete invariant for equivalence in the bicategory over
an algebraically closed field. The unique simple object up to equivalence
is the rank-one category of finite-dimensional vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory
universe u v w
variable {k : Type w} [Field k] {X Y : TwoVect.{v,u} k}

/-- Promote a linear equivalence to an equivalence by linear 1-cells. -/
def ofEquivalence (e : X.carrier ≌ Y.carrier) [e.functor.Additive] [e.functor.Linear k] :
    Bicategory.Equivalence X Y :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := homOf e.functor) (g := homOf e.inverse)
    (ObjectProperty.isoMk _ e.unitIso) (ObjectProperty.isoMk _ e.counitIso)

/-- Forget to an equivalence of categories, keeping the same functors. -/
def underlyingEquivalence (a : Bicategory.Equivalence X Y) : X.carrier ≌ Y.carrier :=
  CategoryTheory.Equivalence.mk a.hom.obj a.inv.obj
    ((rightExactLinear k X X).ι.mapIso a.unit)
    ((rightExactLinear k Y Y).ι.mapIso a.counit)

/-- Equivalent objects have the same number of simple classes. -/
theorem rank_eq (a : Bicategory.Equivalence X Y) : rank X = rank Y :=
  Nat.card_congr (SimpleClass.equivOfEquivalence (underlyingEquivalence a))

section Classification
variable {K : Type u} [Field K] {A B : TwoVect.{u,u+1} K}

/-- The ordinary category of finite-dimensional vector spaces. -/
def vect (K : Type u) [Field K] : TwoVect.{u,u+1} K :=
  ofMultifusion K (FGModuleCat.{u} K)

@[simp] theorem rank_vect (K : Type u) [Field K] : rank (vect K) = 1 := by
  let := FiniteVectorSpaces.simple_line K
  let : Unique (SimpleClass (FGModuleCat.{u} K)) :=
    ⟨⟨SimpleClass.of (FGModuleCat.of K K)⟩, FiniteVectorSpaces.simpleClass_eq_line K⟩
  exact Nat.card_unique (α := SimpleClass (FGModuleCat.{u} K))

/-- A matching of simples gives an equivalence of split 2-vector spaces. -/
def ofSimpleEquiv (sa : IsSplit K A) (sb : IsSplit K B)
    (e : SimpleClass A ≃ SimpleClass B) : Bicategory.Equivalence A B := by
  let c := labels A
  let d := c.trans e
  let P := SimpleClass.gradedEquivalence c sa A.semisimple
  let Q := SimpleClass.gradedEquivalence d sb B.semisimple
  letI : P.functor.Linear K := inferInstanceAs ((SimpleClass.multiplicities c).Linear K)
  letI : P.functor.Additive := inferInstanceAs (SimpleClass.multiplicities (k := K) c).Additive
  letI : Q.functor.Linear K := inferInstanceAs ((SimpleClass.multiplicities d).Linear K)
  letI : Q.functor.Additive := inferInstanceAs (SimpleClass.multiplicities (k := K) d).Additive
  letI : (P.trans Q.symm).functor.Additive := inferInstanceAs (P.functor ⋙ Q.inverse).Additive
  letI : (P.trans Q.symm).functor.Linear K := inferInstanceAs ((P.functor ⋙ Q.inverse).Linear K)
  exact ofEquivalence (P.trans Q.symm)

variable [IsAlgClosed K]

theorem equivalent_iff_rank_eq :
    Nonempty (Bicategory.Equivalence A B) ↔ rank A = rank B := by
  refine ⟨fun ⟨a⟩ => rank_eq a, fun h => ?_⟩
  let := FiniteAbelianCategory.finite_simples (k := K) (C := A)
  let := FiniteAbelianCategory.finite_simples (k := K) (C := B)
  let := Fintype.ofFinite (SimpleClass A)
  let := Fintype.ofFinite (SimpleClass B)
  refine ⟨ofSimpleEquiv (split_of_isAlgClosed A K) (split_of_isAlgClosed B K)
    (Fintype.equivOfCardEq ?_)⟩
  simpa only [rank, Nat.card_eq_fintype_card] using h

/-- There are as many simple 1-cells as elementary matrices. -/
theorem rank_hom (A B : TwoVect.{u,u+1} K) :
    Nat.card (SimpleClass (A ⟶ B)) = rank A * rank B := by
  let E := matrixEquivalence A B (split_of_isAlgClosed A K) (split_of_isAlgClosed B K)
  exact (Nat.card_congr (SimpleClass.equivOfEquivalence E)).trans (rank_tensor A B)

/-- The identity functor is simple exactly when there is one simple class. -/
theorem simple_iff_rank_one (A : TwoVect.{u,u+1} K) : SimpleObject A ↔ rank A = 1 := by
  have h : Module.finrank K (𝟙 A ⟶ 𝟙 A) = rank A :=
    End.linearEquiv.symm.finrank_eq.trans (finrank_endId (split_of_isAlgClosed A K))
  rw [← h]
  exact ⟨fun _ => finrank_endomorphism_simple_eq_one K (𝟙 A),
    (LocallyFiniteSemisimple.semisimple (k := K) (𝟙 A)).simple_of_end_finrank_one K⟩

/-- Every simple object is equivalent to the category of finite-dimensional spaces. -/
theorem simple_iff_equivalent_vect (A : TwoVect.{u,u+1} K) :
    SimpleObject A ↔ Nonempty (Bicategory.Equivalence A (vect K)) := by
  rw [simple_iff_rank_one, equivalent_iff_rank_eq, rank_vect]

instance simple_vect : SimpleObject (vect K) :=
  (simple_iff_rank_one _).mpr (rank_vect K)

end Classification
end CatLib.TwoCategory.TwoVect
