/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:00:38 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.SplitPairingNorm
public import CatLib.FusionCategory.GoodReduction.VacuumNorm
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Dimension of a rigid recoupling over a split field -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.RigidForm
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [Field k] (P : N.RigidForm k)

/-- Sum of squared norms, written in the vacuum channels. -/
def dimension : k := ∑ a, (P.inverseNorm a)⁻¹

@[simp] theorem dimension_map {K : Type} [Field K] (f : k →+* K) :
    (P.map f).dimension = f P.dimension := by
  simp [dimension,inverseNorm_map,map_sum]

/-- Compare the scalar formula with the intrinsic dimension of any split
category presented by these matrices, with the given simple comparisons. -/
theorem dimension_equivalence {C : Type*} [Category.{0} C] [FusionCategory k C]
    (split : IsSplit k C) (E : P.Space ≌ C) [E.functor.Monoidal] [E.functor.Linear k]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    P.dimension = categoricalDimOfIso k s := by
  let := P.fusion
  let := SimpleClass.fintype k C
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let l : I ≃ SimpleClass P.Space := GradedVec.simpleClassEquiv k
  let q := l.trans (SimpleClass.equivOfEquivalence E)
  unfold dimension categoricalDimOfIso
  apply Fintype.sum_equiv q
  intro a
  let X := P.line a
  let Y := P.line (P.dual a)
  let : Simple X := GradedVec.simple_line k a
  let A : ExactPairing X Y := P.pairing a (P.dual a) rfl
  let B : ExactPairing Y X := P.pairing (P.dual a) a (P.invol a).symm
  let e : (q a).rep ≅ E.functor.obj X :=
    SimpleClass.mapRepIso E.functor (l a) ≪≫ E.functor.mapIso (SimpleClass.repOfIso X)
  exact (P.pairing_norm a).symm.trans
    ((pairingNorm_map k E.functor (a := A) (b := B)).symm.trans
      (pairingNorm_eq_of_iso_split split (mapExactPairing E.functor X Y)
        (mapExactPairing E.functor Y X) e (s (q a))))

end CatLib.FusionMultiplicity.Rules.RigidForm
