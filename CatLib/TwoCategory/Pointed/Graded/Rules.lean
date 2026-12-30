/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:53:54 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Graded.Convolution
public import CatLib.TwoCategory.Pointed.Graded.Condensation

/-! # Fusion and duality rules for graded 2-vector spaces

The support and regular convolution formulas hold over any field.
Over an algebraically closed field, the rank of the hom category is the
coefficient of the identity in a product with the grading reversed in the
first factor. This gives the duality pairing on classes. The invertible
classes for convolution are exactly the simple ones.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.GradedTwoVect
open CategoryTheory
universe u w
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type w} [Group G] [Finite G]
  (X Y : GradedTwoVect k G)

/-- The rank pairing of graded categories is computed by the degree of the
identity in their convolution with reversed grades. -/
theorem rank_pairing :
    rank (convolution (reverseGrades X) Y) 1 = Nat.card (SimpleClass (X ⟶ Y)) := by
  let := Fintype.ofFinite G
  rw [rank_convolution_right, rank_hom]
  refine Finset.sum_congr rfl fun g _ => ?_
  change rank X ((1 * g⁻¹)⁻¹) * rank Y g = _
  simp

omit [IsAlgClosed k] in
/-- Nonvanishing exactly tracks ordered products of supports. -/
theorem support_convolution (h : G) :
    0 < rank (convolution X Y) h ↔ ∃ a b, 0 < rank X a ∧ 0 < rank Y b ∧ a * b = h := by
  let := Fintype.ofFinite G
  rw [rank_convolution, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨a, _, e⟩
    exact ⟨a, a⁻¹ * h, Nat.pos_of_mul_pos_right e, Nat.pos_of_mul_pos_left e, mul_inv_cancel_left _ _⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, Finset.mem_univ _, Nat.mul_pos ha (by simpa using hb)⟩

/-- Even a one-sided inverse forces simplicity, by multiplicativity of total rank. -/
theorem simple_iff_invertible :
    SimpleObject X ↔ ∃ Z, Nonempty (Bicategory.Equivalence (convolution X Z) (delta k 1)) := by
  let := Fintype.ofFinite G
  refine ⟨fun h => ⟨reverseGrades X, (simple_inverse X h).1⟩, ?_⟩
  rintro ⟨Z, h⟩
  have e : totalRank (convolution X Z) = totalRank (delta k (1 : G)) :=
    congrArg (fun r : G → ℕ => ∑ g, r g) ((equivalent_iff _ _).mp h)
  rw [totalRank_convolution, (simple_iff_totalRank_one _).mp (simple_delta k (1 : G))] at e
  exact (simple_iff_totalRank_one X).mpr (Nat.eq_one_of_mul_eq_one_right e)

variable {I : Type} [Finite I] (D : I → GradedTwoVect k G)

/-- Distributivity over a finite sum in the left variable, including the empty sum. -/
def sumLeft : DirectSum (fun i => convolution (D i) X) (convolution (sum D) X) := by
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite I
  apply Nonempty.some
  apply (directSum_iff_rank _ _).mpr
  intro h
  simp only [rank_convolution, rank_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Distributivity over a finite sum in the right variable. -/
def sumRight : DirectSum (fun i => convolution X (D i)) (convolution X (sum D)) := by
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite I
  apply Nonempty.some
  apply (directSum_iff_rank _ _).mpr
  intro h
  simp only [rank_convolution, rank_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

variable (k G)

/-- The regular graded object contains each degree once. -/
def regular : GradedTwoVect k G := ofRank k (fun _ => 1)

omit [IsAlgClosed k] [Group G] [Finite G] in
@[simp] theorem rank_regular (g : G) : rank (regular k G) g = 1 := by
  simp [regular]

omit [Group G] in
theorem regular_generates : Generates (regular k G) :=
  (generates_iff _).mpr (fun g => by simp)

variable {k G} [Fintype G]

omit [IsAlgClosed k] in
/-- The product with the regular object has constant rank given by total rank. -/
theorem rank_convolution_regular (h : G) :
    rank (convolution X (regular k G)) h = totalRank X := by
  simp [totalRank, rank_convolution]

omit [IsAlgClosed k] in
theorem rank_regular_convolution (h : G) :
    rank (convolution (regular k G) X) h = totalRank X := by
  simp [totalRank, rank_convolution_right]

end CatLib.TwoCategory.GradedTwoVect
