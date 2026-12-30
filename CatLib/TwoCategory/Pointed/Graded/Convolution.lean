/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:44:57 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Graded.Reindex

/-! # Convolution of graded 2-vector spaces

For each ordered factorization `h = g * (g⁻¹ * h)`, take the split category
on pairs of simple labels. The rank formulas hold over any field.
Over an algebraically closed field, `pieceDeligne` identifies these
summands as Deligne products. The equivalences below concern objects
of the bicategory and make no assertion of higher coherence. The grading
group need not be commutative.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.GradedTwoVect
open CategoryTheory
universe u w
variable {k : Type u} [Field k] {G : Type w} [Group G] [Finite G]
  (X Y Z : GradedTwoVect k G)

/-- The summand indexed by the first factor in an ordered factorization of `h`. -/
def piece (h : G) (i : Fin (Nat.card G)) : TwoVect.{u,u+1} k :=
  TwoVect.tensor (X.obj (order G i)) (Y.obj ((order G i)⁻¹ * h))

/-- The full universal property of the product in each summand. -/
def pieceDeligne [IsAlgClosed k] (h : G) (i : Fin (Nat.card G)) :
    DeligneTensorProduct.{u,u+1} k (X.obj (order G i)) (Y.obj ((order G i)⁻¹ * h))
      (piece X Y h i) :=
  TwoVect.deligne _ _

/-- Graded convolution on objects. -/
def convolution : GradedTwoVect k G :=
  ⟨fun h => TwoVect.sum (piece X Y h)⟩

/-- Inclusions, projections, orthogonality and both universal properties
of the direct sum presenting each homogeneous component. -/
def fibreDirectSum (h : G) :
    DirectSum (piece X Y h) ((convolution X Y).obj h) :=
  TwoVect.directSum _

section Arithmetic
variable [Fintype G]

/-- Compute the rank by ordinary noncommutative group convolution. -/
theorem rank_convolution (h : G) :
    rank (convolution X Y) h = ∑ g, rank X g * rank Y (g⁻¹ * h) := by
  rw [← Equiv.sum_comp (order G)]
  change TwoVect.rank (TwoVect.sum (piece X Y h)) = _
  simp only [TwoVect.rank_sum, piece, TwoVect.rank_tensor, rank]

theorem rank_convolution_right (h : G) :
    rank (convolution X Y) h = ∑ g, rank X (h * g⁻¹) * rank Y g := by
  rw [rank_convolution, ← Equiv.sum_comp (Equiv.divLeft h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change rank X (h / g) * rank Y ((h / g)⁻¹ * h) = _
  simp [div_eq_mul_inv, mul_assoc]

@[simp] theorem totalRank_convolution :
    totalRank (convolution X Y) = totalRank X * totalRank Y := by
  simp only [totalRank, rank_convolution, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft a⁻¹) (rank Y)]
  rfl

end Arithmetic

variable [IsAlgClosed k]

/-- Convolution by a simple on the left translates the grades by left multiplication. -/
def translateLeft (a : G) :
    Bicategory.Equivalence (convolution (delta k a) X) (reindex (Equiv.mulLeft a) X) := by
  classical
  letI := Fintype.ofFinite G
  apply Nonempty.some
  rw [equivalent_iff]
  funext h
  simp [rank_convolution, ite_mul]

/-- The corresponding right translation. -/
def translateRight (a : G) :
    Bicategory.Equivalence (convolution X (delta k a)) (reindex (Equiv.mulRight a) X) := by
  classical
  letI := Fintype.ofFinite G
  apply Nonempty.some
  rw [equivalent_iff]
  funext h
  simp [rank_convolution_right, mul_ite]

/-- Multiplication of simple grades, realized by a graded adjoint equivalence. -/
def convolution_delta (k : Type u) [Field k] [IsAlgClosed k] (a b : G) :
    Bicategory.Equivalence (convolution (delta k a) (delta k b)) (delta k (a * b)) := by
  simpa using translateLeft (delta k b) a

/-- The unit in the degree of the identity acts by left convolution. -/
def leftUnit : Bicategory.Equivalence (convolution (delta k 1) X) X := by
  apply Nonempty.some
  rw [equivalent_iff, (equivalent_iff _ _).mp ⟨translateLeft X 1⟩]
  funext h
  change rank X ((1 : G)⁻¹ * h) = _
  simp

/-- The unit in the degree of the identity acts by right convolution. -/
def rightUnit : Bicategory.Equivalence (convolution X (delta k 1)) X := by
  apply Nonempty.some
  rw [equivalent_iff, (equivalent_iff _ _).mp ⟨translateRight X 1⟩]
  funext h
  change rank X (h * (1 : G)⁻¹) = _
  simp

/-- Reindex the ordered triples with product `h` to compare the two bracketings. -/
def convolutionAssoc :
    Bicategory.Equivalence (convolution (convolution X Y) Z) (convolution X (convolution Y Z)) := by
  letI := Fintype.ofFinite G
  apply Nonempty.some
  rw [equivalent_iff]
  funext h
  simp only [rank_convolution, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft a)]
  simp [mul_assoc]

/-- Inverting the grades reverses the order of convolution. -/
def reverseConvolution :
    Bicategory.Equivalence (reverseGrades (convolution X Y))
      (convolution (reverseGrades Y) (reverseGrades X)) := by
  letI := Fintype.ofFinite G
  apply Nonempty.some
  rw [equivalent_iff]
  funext h
  change rank (convolution X Y) h⁻¹ = _
  rw [rank_convolution_right, rank_convolution, ← Equiv.sum_comp (Equiv.inv G)]
  refine Finset.sum_congr rfl fun a _ => ?_
  change rank X (h⁻¹ * (a⁻¹)⁻¹) * rank Y a⁻¹ = rank Y a⁻¹ * rank X ((a⁻¹ * h)⁻¹)
  simp [mul_comm (rank X _)]

/-- Relabelling by a group isomorphism preserves convolution up to equivalence. -/
def reindexConvolution {H : Type*} [Group H] [Finite H] (e : G ≃* H) :
    Bicategory.Equivalence (reindex e.toEquiv (convolution X Y))
      (convolution (reindex e.toEquiv X) (reindex e.toEquiv Y)) := by
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  apply Nonempty.some
  rw [equivalent_iff]
  funext h
  rw [rank_reindex, rank_convolution, rank_convolution, ← Equiv.sum_comp e.symm.toEquiv]
  simp

/-- Each simple has an inverse for the product on equivalence classes. -/
theorem simple_inverse (hx : SimpleObject X) :
    Nonempty (Bicategory.Equivalence (convolution X (reverseGrades X)) (delta k 1)) ∧
    Nonempty (Bicategory.Equivalence (convolution (reverseGrades X) X) (delta k 1)) := by
  let := Fintype.ofFinite G
  obtain ⟨a, ha⟩ := (simple_iff_delta X).mp hx
  have h : rank (reverseGrades X) = rank (delta k a⁻¹) := by
    rw [← reverseGrades_delta]
    exact funext fun g => congrFun ((equivalent_iff _ _).mp ha).symm g⁻¹
  have hl := (equivalent_iff _ _).mp ⟨convolution_delta k a a⁻¹⟩
  have hr := (equivalent_iff _ _).mp ⟨convolution_delta k a⁻¹ a⟩
  rw [equivalent_iff, equivalent_iff]
  constructor
  · funext g
    rw [rank_convolution, h, ← (equivalent_iff _ _).mp ha, ← rank_convolution, hl, mul_inv_cancel]
  · funext g
    rw [rank_convolution, h, ← (equivalent_iff _ _).mp ha, ← rank_convolution, hr, inv_mul_cancel]

end CatLib.TwoCategory.GradedTwoVect
