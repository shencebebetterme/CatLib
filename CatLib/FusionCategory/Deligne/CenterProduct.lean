/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:18:23 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.CenterFactors
public import CatLib.FusionCategory.Deligne.CenterCriterion
public import CatLib.FusionCategory.Dimension.Deligne
public import CatLib.FusionCategory.Witt.Presentation

/-! # Drinfeld centers preserve fusion Deligne products

For fusion categories `C,D` over an algebraically closed field of characteristic
zero, the central inclusions `Z(C) → Z(C ⊠ D) ← Z(D)` have complementary
images. Consequently their exterior product presents the center as a braided
Deligne product. The factors themselves need no braidings.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §7.13 on Drinfeld
centers, and Müger, *On the structure of modular categories*, §4.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding centerRigid
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (C D : Type (u+1)) [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
local notation "Q" => FusionProduct k C D

/-- The two commuting embeddings exhibit the decomposition
`Z(C ⊠ D) ≃ᵇʳ Z(C) ⊠ Z(D)`. Apply `Product.factorization` to obtain the
braided tensor equivalence on any chosen Deligne model of the source. -/
def centerTensorProduct : Product (center k C) (center k D) (center k Q) := by
  letI := FusionCategory.center k C
  letI := FusionCategory.center k D
  letI := FusionCategory.center k Q
  letI := BraidedFusionCategory.ofExisting k (Center Q)
  let F := centerLeft k C D
  let G := centerRight k C D
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  let gg := Functor.FullyFaithful.ofFullyFaithful G
  refine { F := F, G := G, ff := ff, gg := gg, centralizer := ?_ }
  apply FusionImage.centralizer_of_globalFPDim k F ff G gg (isMugerNondegenerate_center k)
    (centerFactors_centralize k C D)
  rw [globalFPDim_center_of_fusion, globalFPDim_center_of_fusion, globalFPDim_center_of_fusion,
    DeligneTensorProduct.globalFPDim (ofFusion k C D), mul_pow]

end CatLib.Witt
