/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:42:27 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModularBound
public import CatLib.FusionCategory.Dimension.MultifusionBlock
public import CatLib.TensorCategory.Semisimple.MarkedGrothendieckRing

/-! # Finitely many diagonal blocks of categorifications with fixed rules -/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [MultifusionCategory k C]
    {U : C} [Simple U] (u : Retract U (𝟙_ C))

attribute [local instance] blockFusion

/-- A diagonal fusion coefficient is the same coefficient in the ambient category. -/
theorem diagonalMultiplicity (i j t : SimpleClass (Block u u)) :
    fusionMultiplicity k i.rep j.rep t.rep = fusionMultiplicity k ((diagonalLabels k u i).rep)
      ((diagonalLabels k u j).rep) ((diagonalLabels k u t).rep) :=
  diagonalMultiplicity_multifusion k u i j t

section Family
universe u w
variable {I : Type} [Finite I] {R : Type*} [Ring R] {B : BasedRingData I R}
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {J : Type w}
    {A : J → Type u} [∀ j, Category.{0} (A j)] [∀ j, MultifusionCategory K (A j)]
    (Q : ∀ j, Categorification B K (A j)) {V : ∀ j, A j} [∀ j, Simple (V j)]
    (v : ∀ j, Retract (V j) (𝟙_ (A j)))

include Q in
/-- In any family realizing one finite based ring, there are only finitely many
linear tensor equivalence classes of diagonal blocks, even if the chosen unit
summand varies with the category. -/
theorem finite_diagonal_blocks :
    ∃ T : Finset J, ∀ j, ∃ t ∈ T, ∃ e : Block (v t) (v t) ≌ Block (v j) (v j),
      e.functor.Linear K ∧ Nonempty e.functor.Monoidal := by
  classical
  let := Fintype.ofFinite I
  let (j : J) := Fintype.ofEquiv I (Q j).indices
  let b := Finset.univ.sup fun p : I × I × I => (B.coeff p.1 p.2.1 p.2.2).toNat
  apply finite_tensor_family_of_bounded_rank_and_multiplicity K (fun j => Block (v j) (v j))
      (r := Nat.card I) (B := b)
  · intro j
    exact (Nat.card_le_card_of_injective _ (diagonalLabels K (v j)).injective).trans_eq
      (Nat.card_congr (Q j).indices.symm)
  · intro j a c d
    rw [diagonalMultiplicity]
    let q := Q j
    let l (x : SimpleClass (Block (v j) (v j))) := q.indices.symm (diagonalLabels K (v j) x)
    have e := q.coeff_eq_finrank K (l a) (l c) (l d)
    have label (x : SimpleClass (Block (v j) (v j))) : q.indices (l x) = diagonalLabels K (v j) x :=
      q.indices.apply_symm_apply _
    rw [label, label, label] at e
    change Module.finrank K _ ≤ _
    exact (show Module.finrank K _ = (B.coeff (l a) (l c) (l d)).toNat from
      (congrArg Int.toNat e).symm).le.trans (Finset.le_sup (f := fun p : I × I × I =>
        (B.coeff p.1 p.2.1 p.2.2).toNat) (Finset.mem_univ (l a, l c, l d)))

end Family
end CatLib.BlockMorita
