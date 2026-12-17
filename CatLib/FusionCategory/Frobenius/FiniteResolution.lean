/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:11:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteFree
public import CatLib.FusionCategory.Frobenius.Syzygy

/-! # A resolution by bimodules with finite middle object

Apply the noetherian argument of Proposition 3.1 to the infinite algebra
of braid coinvariants. Every term is free with a representable middle
factor, even though the two outside factors need not be representable.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
  bimodAbelian

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)
local notation "B" => total X
local notation "J" => Ind.yoneda (C := C)
local notation "D" => Bimod (Mon.mk (total X)) (Mon.mk (total X))

/-- Any bimodule finite on simple multiplicities has a resolution
with a finite middle object in every degree. -/
theorem finite_resolution (P : D) (h : FiniteBimod X P) :
    ∃ T : ProjectiveResolution P, ∀ n : ℕ, ∃ V : C,
      T.complex.X n = freeBimod B ((J).obj V) := by
  let I := Subtype (FiniteBimod X)
  have covers (z : I) : ∃ (V : C) (g : freeBimod B ((J).obj V) ⟶ z.val), Epi g :=
    finite_presentation X z.property
  choose V π hπ using covers
  let F := fun z : I => freeBimod B ((J).obj (V z))
  let : ∀ z, Epi (π z) := hπ
  have closed (z : I) : FiniteBimod X (kernel (π z)) :=
    finite_kernel X (π z) (free_finiteBimod X (V z))
  let Z : I := ⟨P,h⟩
  refine ⟨Syzygy.resolution (F := F) π closed Z
    (fun z => ind_free_projective B ((J).obj (V z))), fun n => ?_⟩
  exact ⟨V (Syzygy.stage (F := F) π closed Z n), rfl⟩

/-- The second resolution in Proposition 3.1 for the regular bimodule. -/
theorem regular_resolution :
    ∃ T : ProjectiveResolution (Bimod.regular (Mon.mk B)), ∀ n : ℕ, ∃ V : C,
      T.complex.X n = freeBimod B ((J).obj V) :=
  finite_resolution X _ (regular_finiteBimod X)

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
