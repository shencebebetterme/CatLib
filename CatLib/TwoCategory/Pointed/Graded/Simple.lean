/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:41:12 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Graded.Sums

/-! # Simple graded 2-vector spaces and components

A simple is equivalent to a copy of vector spaces concentrated in one
degree. The components are exactly the individual degrees. In particular,
the equivalence with the grading set holds even for the empty grading.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.GradedTwoVect
open CategoryTheory Limits
universe u w
variable (k : Type u) [Field k] {G : Type w}

/-- A realization of any prescribed family of nonnegative ranks. -/
def ofRank (r : G → ℕ) : GradedTwoVect k G :=
  ⟨fun g => TwoVect.graded k (ULift.{u} (Fin (r g)))⟩

@[simp] theorem rank_ofRank (r : G → ℕ) : rank (ofRank k r) = r := by
  funext g
  simp [rank, ofRank]

/-- The simple labelled by `g` has the ordinary category of finite
dimensional vector spaces in that degree, zero elsewhere. -/
def delta (g : G) : GradedTwoVect k G := by
  classical
  exact ⟨fun h => if h = g then TwoVect.vect k else TwoVect.graded k (ULift.{u} (Fin 0))⟩

@[simp] theorem delta_obj (g : G) : (delta k g).obj g = TwoVect.vect k := by
  simp [delta]

@[simp] theorem rank_delta [DecidableEq G] (g h : G) :
    rank (delta k g) h = if h = g then 1 else 0 := by
  by_cases e : h = g <;> simp [rank, delta, e]

variable [IsAlgClosed k]

theorem delta_equivalent_iff (g h : G) :
    Nonempty (Bicategory.Equivalence (delta k g) (delta k h)) ↔ g = h := by
  classical
  rw [equivalent_iff]
  exact ⟨fun e => by simpa using congrFun e g, by rintro rfl; rfl⟩

variable [Finite G]

theorem simple_delta (g : G) : SimpleObject (delta k g) := by
  classical
  let := Fintype.ofFinite G
  rw [simple_iff_totalRank_one]
  simp [totalRank]

variable {k}

/-- The graded simples, up to bicategorical equivalence. -/
theorem simple_iff_delta (X : GradedTwoVect k G) :
    SimpleObject X ↔ ∃ g, Nonempty (Bicategory.Equivalence (delta k g) X) := by
  classical
  let := Fintype.ofFinite G
  simp only [simple_iff_totalRank_one, totalRank, equivalent_iff]
  constructor
  · intro h
    have hp : 0 < ∑ g, rank X g := h.symm ▸ Nat.one_pos
    obtain ⟨g, _, hg⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hp
    have e := Finset.add_sum_erase Finset.univ (rank X) (Finset.mem_univ g)
    rw [h] at e
    have hz : ∑ i ∈ Finset.univ.erase g, rank X i = 0 := by omega
    refine ⟨g, funext fun i => ?_⟩
    rw [rank_delta]
    split
    · subst i
      omega
    · exact ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i
        (Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ i⟩)).symm
  · rintro ⟨g, e⟩
    simp [← e]

/-- Index the summands by a choice of grade and a simple label in that grade. -/
def decomposition (X : GradedTwoVect k G) :
    DirectSum (fun i => delta k (order (Σ g, Fin (rank X g)) i).1) X := by
  classical
  letI := Fintype.ofFinite G
  apply Nonempty.some
  apply (directSum_iff_rank _ _).mpr
  intro g
  rw [Equiv.sum_comp (order (Σ g, Fin (rank X g))) (fun i => rank (delta k i.1) g)]
  rw [Fintype.sum_sigma, Finset.sum_eq_single g]
  · simp
  · intro h _ e
    simp [Ne.symm e]
  · simp

variable (k G)

theorem hasSimpleDecompositions : HasSimpleDecompositions (GradedTwoVect k G) :=
  fun X => ⟨_, _, fun _ => simple_delta k _, ⟨decomposition X⟩⟩

theorem finiteSimpleObjects : FiniteSimpleObjects (GradedTwoVect k G) := by
  refine ⟨_, fun i => delta k (order G i), fun _ => simple_delta k _, fun X h => ?_⟩
  obtain ⟨g, hg⟩ := (simple_iff_delta X).mp h
  exact ⟨(order G).symm g, by simpa using hg⟩

variable {k G}

/-- Graded 2-vector spaces are linked precisely when their supports meet. -/
theorem linked_iff (X Y : GradedTwoVect k G) :
    Linked X Y ↔ ∃ g, 0 < rank X g ∧ 0 < rank Y g := by
  let := Fintype.ofFinite G
  let := FiniteAbelianCategory.finite_simples (k := k) (C := X ⟶ Y)
  have h : Linked X Y ↔ 0 < Nat.card (SimpleClass (X ⟶ Y)) := by
    constructor
    · rintro ⟨F, hF⟩
      let := (LocallyFiniteSemisimple.semisimple (k := k) F).nonempty_simpleClass hF
      exact Nat.card_pos
    · intro h
      obtain ⟨i⟩ := (Nat.card_pos_iff.mp h).1
      exact ⟨i.rep, Simple.not_isZero _⟩
  rw [h, rank_hom, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Nat.pos_iff_ne_zero]

variable (k)

@[simp] theorem linked_delta_iff (g h : G) :
    Linked (delta k g) (delta k h) ↔ g = h := by
  classical
  have hp (a b : G) : 0 < rank (delta k a) b ↔ b = a := by
    by_cases h : b = a <;> simp [h]
  simp only [linked_iff, hp, exists_eq_left]

/-- Each degree represents exactly one component. -/
def components (G : Type w) [Finite G] :
    G ≃ Components k (GradedTwoVect k G) := by
  classical
  refine Equiv.ofBijective (fun g => Quotient.mk _ ⟨delta k g, simple_delta k g⟩) ⟨?_, ?_⟩
  · exact fun g h e => (linked_delta_iff k g h).mp (Quotient.exact e)
  · intro x
    induction x using Quotient.inductionOn with
    | _ X =>
      obtain ⟨g, e⟩ := (simple_iff_delta X.val).mp X.property
      refine ⟨g, Quotient.sound (show Linked (delta k g) X.val from ?_)⟩
      rw [linked_iff, ← (equivalent_iff _ _).mp e]
      exact ⟨g, by simp⟩

end CatLib.TwoCategory.GradedTwoVect
