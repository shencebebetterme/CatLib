/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:30:34 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Condensation
public import CatLib.FusionCategory.Pointed.Marked.Representations
public import CatLib.FusionCategory.Witt.LagrangianFunctions
public import CatLib.FusionCategory.Witt.Product

/-! # The local-module product of marked pointed extensions of Rep(B) -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory FiniteGroupRepresentations Deequivariantization Base
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k B : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommGroup B] [Fintype B]
    {X Y : (repBase k B).Extension} {Z : Witt.Model k}

theorem function_dimension (L : LinearBraidedEmbedding k (FDRep k B) Z.C) :
    fusionFPDim k (algebra L.F).X = Nat.card B := by
  let := symmetricFusionStructure k B
  let b : Module.Basis B k (functions k B) := Pi.basisFun k B
  change fusionFPDim k (L.F.obj (functions k B)) = _
  rw [fusionFPDim_map k L.F (fun V W => (Functor.Monoidal.μIso L.F V W).symm)
    (Functor.Monoidal.εIso L.F).symm, fusionFPDim_eq_finrank, Module.finrank_eq_nat_card_basis b]

/-- Take the algebra of functions under any embedding carrying each character
to the exterior product of its two images with the second dualized. The free
module on the first image supplies the marking of the product. -/
theorem rep_condensation (p : Witt.Product X.model Y.model Z)
    (L : LinearBraidedEmbedding k (FDRep k B) Z.C)
    (l : ∀ χ, images (S := repBase k B) L χ = antiMap p χ) :
    ∃ ha : IsConnectedEtaleAlgebraObject k (algebra L.F).X,
      Induces (component X * component Y) (first p) (algebra L.F).X ha := by
  let := L.ff.full
  let := L.ff.faithful
  have h := functionAlgebra_connectedEtale L.F
  exact ⟨h,condensation p L l _ h (function_dimension (Z := Z) L)
    (L.F.obj_mem_essImage (functions k B))⟩

/-- The group operation agrees with the marked condensation construction on
the actual Deligne product. -/
theorem rep_product (X Y : (repBase k B).Extension) :
    let p := X.model.tensorProduct Y.model
    ∃ L : LinearBraidedEmbedding k (FDRep k B) (X.model.tensor Y.model).C,
      (∀ χ, images (S := repBase k B) L χ = antiMap p χ) ∧
      ∃ ha : IsConnectedEtaleAlgebraObject k (algebra L.F).X,
        Induces (component X * component Y) (first p) (algebra L.F).X ha := by
  let p := X.model.tensorProduct Y.model
  obtain ⟨L,l⟩ := exists_anti p
  exact ⟨L,l,rep_condensation p L l⟩

end CatLib.PointedBraidedFusion