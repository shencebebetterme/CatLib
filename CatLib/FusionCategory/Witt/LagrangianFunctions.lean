/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:45:59 +08:00
-/
module

public import CatLib.FusionCategory.Witt.LagrangianEmbedding
public import CatLib.TensorCategory.Deequivariantization.BraidedFusion
public import CatLib.Models.FiniteGroupRepresentations.Dimension

/-! # The function algebra of a Lagrangian representation subcategory

For a self-centralizing copy of Rep(G), the image of k^G is a Lagrangian
algebra. Its endomorphism space has dimension |G|, since the regular
representation represents the forgetful functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory Limits FiniteGroupRepresentations
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
  {C : Type*} [Category* C] [BraidedFusionCategory k C]
  (F : FDRep k G ⥤ C) [F.Braided] [F.Additive] [IsTensorFunctor k F] [F.Full]

/-- The regular representation has as many independent endomorphisms as its
FP dimension, also after applying the embedding. -/
theorem representationAlgebra_rank :
    fusionFPDim k (algebra F).X = (Module.finrank k ((algebra F).X ⟶ (algebra F).X) : ℝ) := by
  let := FiniteGroupRepresentations.symmetricFusionStructure k G
  let V := functions k G
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  let L := LinearEquiv.ofBijective (F.mapLinearMap k (X := V) (Y := V)) (ff.map_bijective V V)
  change fusionFPDim k (F.obj V) = (Module.finrank k (F.obj V ⟶ F.obj V) : ℝ)
  rw [fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm, ← L.finrank_eq, (functionsHomEquiv k G V).finrank_eq,
    fusionFPDim_eq_finrank]

/-- A Lagrangian embedding of Rep(G) yields a Lagrangian algebra by
transporting the regular function algebra into the ambient category. -/
theorem representationAlgebra_lagrangian (nd : IsMugerNondegenerate C)
    (lag : IsLagrangianEmbedding k C F) : IsLagrangianAlgebra k (algebra F).X := by
  let := FiniteGroupRepresentations.symmetricFusionStructure k G
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let := FiniteAbelianCategory.finite_simples (C := FDRep k G) (k := k)
  let := Fintype.ofFinite (SimpleClass (FDRep k G))
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  have dim := FusionImage.globalFPDim_sq_of_selfCentralizing k F ff nd lag.2
  rw [FiniteGroupRepresentations.globalFPDim k G] at dim
  refine ⟨functionAlgebra_connectedEtale F, ?_⟩
  change fusionFPDim k (F.obj (functions k G)) ^ 2 = _
  let b : Module.Basis G k (functions k G) := Pi.basisFun k G
  rw [fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank, Module.finrank_eq_nat_card_basis b]
  exact dim

end CatLib.Deequivariantization
