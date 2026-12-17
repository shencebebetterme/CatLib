/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:50:47 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FreeLocalEmbedding
public import CatLib.FusionCategory.Witt.SimplePairs
public import CatLib.FusionCategory.Center.LagrangianRank
public import CatLib.FusionCategory.Center.DualMultiplicity
public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition

/-! # Rank of a Lagrangian with a block decomposition

For complementary braided embeddings, Hom dimensions of tensor products
factor. Summing over all pairs of blocks retains the cross terms between
branches with common constituents.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X M D : Model k}
    (p : Product X M D)

omit [CharZero k] in
/-- The Künneth formula on the two slices of a braided product. -/
theorem hom_finrank (H H' : X.C) (P P' : M.C) :
    Module.finrank k (p.F.obj H ⊗ p.G.obj P ⟶ p.F.obj H' ⊗ p.G.obj P') =
      Module.finrank k (H ⟶ H') * Module.finrank k (P ⟶ P') := by
  let := SimpleClass.fintype k D.C
  let := SimpleClass.fintype k X.C
  let S := FusionImage.classes k p.F p.ff
  have ns := FusionImage.nondegenerate_image k p.F p.ff X.nd
  have hx (V : X.C) : S.property (p.F.obj V) :=
    (FusionImage.property k p.F p.ff _).mpr (p.F.obj_mem_essImage V)
  have hm (V : M.C) : S.centralizer.property (p.G.obj V) := by
    rw [FusionImage.centralizer_eq k p.F p.ff p.G p.gg p.centralizer]
    exact (FusionImage.property k p.G p.gg _).mpr (p.G.obj_mem_essImage V)
  let f := LinearEquiv.ofBijective (p.F.mapLinearMap k) (p.ff.map_bijective H' H)
  let g := LinearEquiv.ofBijective (p.G.mapLinearMap k) (p.gg.map_bijective P P')
  rw [ClosedSimpleClasses.tensorProduct_hom_finrank
    (fun i s t => ClosedSimpleClasses.eq_unit_of_mem_centralizer ns i s t)
    (hx H) (hm P) (hx H') (hm P'), ← f.finrank_eq, ← g.finrank_eq,
    hom_finrank_symmetric k H' H]

/-- The rank is the entrywise inner product of the two branch Gram matrices. -/
theorem lagrangian_rank {ι : Type*} [Fintype ι] {A : D.C} [MonObj A]
    (lag : IsLagrangianAlgebra k A) (H : ι → X.C) (P : ι → M.C)
    (blocks : A ≅ ⨁ fun i => p.F.obj (H i) ⊗ p.G.obj (P i)) :
    Nat.card (SimpleClass (RightModules A)) =
      ∑ i, ∑ j, Module.finrank k (H i ⟶ H j) * Module.finrank k (P i ⟶ P j) := by
  let := lag.1.1.1
  let := SimpleClass.fintype k D.C
  let V := fun i => p.F.obj (H i) ⊗ p.G.obj (P i)
  rw [← CentralCondensation.lagrangian_end_finrank A lag D.nd,
    (Linear.homCongr k blocks blocks).finrank_eq,
    (biproductHomLinearEquiv k V _).finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [hom_finrank_symmetric k (V i), (biproductHomLinearEquiv k V _).finrank_eq,
    Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun j _ => (hom_finrank_symmetric k (V j) (V i)).trans
    (p.hom_finrank _ _ _ _)

end CatLib.Witt.Product
