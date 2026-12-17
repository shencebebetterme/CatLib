/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:14:03 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Comparison
public import CatLib.FusionCategory.ModularHeight.BlockRank
public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.CategoryTheory.Abelian.BasicFiberUniqueness

/-! # The diagonal Lagrangian in a braided product

Transport the canonical algebra of the center across a comparison of
products. Its multiplicities follow from the induction adjunction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory Limits FusionCenter DeligneTensorProduct FusionImage
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z T : Model k}

/-- Comparison preserves pure tensors. -/
def comparePair (p : Product X Y Z) (q : Product X Y T) (V : X.C) (W : Y.C) :
    (p.compare q).equiv.functor.obj (p.F.obj V ⊗ p.G.obj W) ≅ q.F.obj V ⊗ q.G.obj W := by
  let D := ofFusion k X.C Y.C
  let A := D.tensor.obj.obj (V,W)
  let a : p.equivalence.equiv.functor.obj A ≅ p.F.obj V ⊗ p.G.obj W :=
    (D.liftIso (pairBilinear k p.F p.G)).app (V,W)
  let b : q.equivalence.equiv.functor.obj A ≅ q.F.obj V ⊗ q.G.obj W :=
    (D.liftIso (pairBilinear k q.F q.G)).app (V,W)
  exact q.equivalence.equiv.functor.mapIso
    (p.equivalence.equiv.inverse.mapIso a.symm ≪≫ p.equivalence.equiv.unitIso.symm.app A) ≪≫ b

omit [CharZero k] in
private theorem dual_rank (i j : SimpleClass X.C) :
    Module.finrank k (i.rep ⊗ j.rep ⟶ 𝟙_ X.C) =
      if fusionDualClass k i = j then 1 else 0 := by
  let := SimpleClass.fintype k X.C
  rw [(Linear.homCongr k (β_ i.rep j.rep) (fusionUnitClassRepIso k).symm).finrank_eq,
    hom_finrank_symmetric, eq_comm (a := fusionDualClass k i)]
  change fusionMultiplicity k j.rep i.rep (fusionUnitClass k).rep = _
  exact_mod_cast fusionMultiplicity_unit k j i

/-- The transported canonical algebra has just one copy of each dual pair. -/
theorem diagonal_rank (p : Product X X.reverse Z) (i j : SimpleClass X.C) :
    let E := (X.centerProduct.compare p).equiv.functor
    Module.finrank k (p.F.obj i.rep ⊗ p.G.obj j.rep ⟶ E.obj (canonicalAlgebra k X.C).X) =
      if fusionDualClass k i = j then 1 else 0 := by
  let := FusionCategory.center k X.C
  let E := (X.centerProduct.compare p).equiv.functor
  let V := X.centerProduct.F.obj i.rep ⊗ X.centerProduct.G.obj j.rep
  let L := (canonicalAlgebra k X.C).X
  let m := LinearEquiv.ofBijective (E.mapLinearMap k)
    ((X.centerProduct.compare p).equiv.fullyFaithfulFunctor.map_bijective V L)
  refine (Linear.homCongr k (X.centerProduct.comparePair p i.rep j.rep).symm
    (Iso.refl (E.obj L))).finrank_eq.trans (m.finrank_eq.symm.trans ?_)
  exact (adjointHomLinearEquiv k (FusionCategory.centralInductionAdjunction k X.C) V
    (𝟙_ X.C)).finrank_eq.trans (dual_rank (X := X) i j)

/-- Diagonal algebra of a nondegenerate braided pair, indexed on the first side. -/
theorem diagonal (p : Product X Y Z) (e : LinearBraidedEquivalence k X.reverse.C Y.C)
    [Fintype (SimpleClass X.C)] :
    ∃ L : Mon Z.C, IsLagrangianAlgebra k L.X ∧
      Nonempty (L.X ≅ ⨁ fun i : SimpleClass X.C =>
        p.F.obj i.rep ⊗ p.G.obj (e.equiv.functor.obj (fusionDualClass k i).rep)) := by
  let := FusionCategory.center k X.C
  let q : Product X X.reverse Z := p.precompose .refl e
  let E := X.centerProduct.compare q
  let L := E.equiv.functor.mapMon.obj (canonicalAlgebra k X.C)
  refine ⟨L,(canonicalAlgebra_lagrangian k X.C).map E.equiv,?_⟩
  let := SimpleClass.fintype k Z.C
  let (A : Z.C) : Projective A := FusionCategory.projective k _
  let P := fun i : SimpleClass X.C => q.F.obj i.rep ⊗ q.G.obj (fusionDualClass k i).rep
  change Nonempty (L.X ≅ ⨁ P)
  apply projective_iso_of_finrank_hom_simple k
  intro c
  obtain ⟨⟨i,j⟩,rfl⟩ := q.simplePairs.1.surjective c
  let v := q.simplePairs.2 i j
  rw [(Linear.homCongr k (Iso.refl _) v).finrank_eq,
    (Linear.homCongr k (Iso.refl _) v).finrank_eq,hom_finrank_symmetric k L.X]
  refine (q.diagonal_rank i j).trans ?_
  rw [(biproductHomLinearEquiv k P _).finrank_eq, Module.finrank_pi_fintype]
  simp only [P,q.hom_finrank,simpleClass_hom_finrank, ite_mul, one_mul,zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ,ite_true]

end CatLib.Witt.Product
