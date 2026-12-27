/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:37:31 +08:00
-/
module
public import CatLib.CategoryTheory.Semisimple.LinearSubcategory

public import CatLib.TwoCategory.Pointed.Graded.Basic
public import CatLib.TwoCategory.TwoVect.Sums

/-! # Block matrices of graded linear functors

For a finite grading set the hom category is equivalent to graded
vector spaces on triples `(g,i,j)`, where `i` and `j` are simple labels in
the grade `g` of the source and target. The block entries are the
multiplicity spaces `Hom(Tⱼ, F_g(Sᵢ))`. This gives the local finiteness,
semisimplicity and rank formulas.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.GradedTwoVect
open CategoryTheory Limits DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false
universe u w
variable {k : Type u} [Field k] {G : Type w} (X Y : GradedTwoVect k G)

/-- The graded rank is the number of simple labels in each component. -/
def rank (g : G) : ℕ := TwoVect.rank (X.obj g)

/-- Number the grades in a small universe to use ordinary finite sums,
without any size restriction on the original label type. -/
def order (G : Type w) [Finite G] : Fin (Nat.card G) ≃ G :=
  letI := Fintype.ofFinite G
  (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm

/-- The degree `g` block is a rectangle of simple labels. -/
abbrev block (g : G) := simpleLabels.{u} (X.obj g) × simpleLabels.{u} (Y.obj g)

variable [Finite G] [IsAlgClosed k]

/-- The linear equivalence assembling all the rectangular blocks. -/
def matrixEquivalence :
    (X ⟶ Y) ≌ GradedVec k (Σ i, block X Y (order G i)) :=
  (Pi.equivalenceOfEquiv (fun g => X.obj g ⟶ Y.obj g) (order G)).symm.trans <|
    (Equivalence.pi (fun i => TwoVect.matrixEquivalence (X.obj (order G i)) (Y.obj (order G i))
      (split_of_isAlgClosed _ k) (split_of_isAlgClosed _ k))).trans <|
        TwoVect.sigmaEquivalence k _

instance matrixAdditive : (matrixEquivalence X Y).functor.Additive where
  map_add {F H} {a b} := by
    ext i x
    exact Preadditive.comp_add _ _ _ _ _ _

instance matrixLinear : (matrixEquivalence X Y).functor.Linear k where
  map_smul a r := by
    ext i x
    exact Linear.comp_smul _ _ _ _ _ _

instance homAbelian : Abelian (X ⟶ Y) := by
  let E := matrixEquivalence X Y
  letI : HasFiniteProducts (X ⟶ Y) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  exact abelianOfEquivalence E.functor

instance homFinite : FiniteAbelianCategory k (X ⟶ Y) :=
  FiniteAbelianCategory.ofLinearEquivalence k (matrixEquivalence X Y)

instance locallyFiniteSemisimple : LocallyFiniteSemisimple k (GradedTwoVect k G) where
  toLocallyLinear := locallyLinear
  homSemisimple A B := Linear.IsFiniteSemisimple.of_equivalence_target
    (matrixEquivalence A B).functor
    (.of_finiteAbelian k _ (GradedVec.semisimple k))

omit [Finite G] in
/-- Two graded categories are equivalent precisely when their ranks agree
in every fibre. -/
theorem equivalent_iff :
    Nonempty (Bicategory.Equivalence X Y) ↔ rank X = rank Y := by
  constructor
  · rintro ⟨e⟩
    exact funext fun g => TwoVect.rank_eq (mapEquivalence (eval k g).toPseudofunctor e)
  · intro h
    exact ⟨equivalence (fun g => (TwoVect.equivalent_iff_rank_eq.mpr (congrFun h g)).some)⟩

/-- The simple 1-cells correspond to individual block entries. -/
def simpleCells :
    SimpleClass (X ⟶ Y) ≃ (Σ i, block X Y (order G i)) :=
  (SimpleClass.equivOfEquivalence (matrixEquivalence X Y)).trans
    (GradedVec.simpleClassEquiv k).symm

variable [Fintype G]

/-- The number of simple 1-cells is the dot product of the two graded ranks. -/
theorem rank_hom : Nat.card (SimpleClass (X ⟶ Y)) = ∑ g, rank X g * rank Y g := by
  rw [Nat.card_congr (simpleCells X Y), Nat.card_sigma, ← Equiv.sum_comp (order G)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Nat.card_prod, Nat.card_congr (TwoVect.labels _), Nat.card_congr (TwoVect.labels _)]
  rfl

/-- The total rank counts all simple objects across the homogeneous categories. -/
def totalRank : ℕ := ∑ g, rank X g

omit [Finite G] in
/-- Endomorphisms of the identity 1-cell have one scalar per simple label. -/
theorem finrank_endId : Module.finrank k (𝟙 X ⟶ 𝟙 X) = totalRank X := by
  change Module.finrank k (∀ g, 𝟙 (X.obj g) ⟶ 𝟙 (X.obj g)) = ∑ g, rank X g
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun g _ =>
    End.linearEquiv.symm.finrank_eq.trans (TwoVect.finrank_endId (split_of_isAlgClosed (X.obj g) k))

/-- The identity 1-cell is simple exactly for total rank one. -/
theorem simple_iff_totalRank_one : SimpleObject X ↔ totalRank X = 1 := by
  rw [← finrank_endId]
  exact ⟨fun _ => finrank_endomorphism_simple_eq_one k (𝟙 X),
    (LocallyFiniteSemisimple.semisimple (k := k) (𝟙 X)).simple_of_end_finrank_one k⟩

end CatLib.TwoCategory.GradedTwoVect
