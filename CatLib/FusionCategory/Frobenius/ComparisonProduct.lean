/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:13:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PointComparison
public import CatLib.FusionCategory.Frobenius.PointCokernel

/-! # The degree-zero product for the comparison

For a chain map into the two-sided resolution, multiplication descends
to the cokernel. Its augmentation is exact on every localized point.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

namespace Hochschild.Bar
variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [Abelian C] [MonoidalPreadditive C] [PreservesFiniteColimits (tensorLeft B)]
    [PreservesFiniteColimits (tensorRight B)]
attribute [local instance] bimodAbelian
local notation "D" => Bimod (Mon.mk B) (Mon.mk B)
local notation "P" => Bimod.regular (Mon.mk B)


theorem productMap_zero (G : ChainComplex D ℕ) (j : G ⟶ complex B P) : G.d 1 0 ≫ j.f 0 ≫ d B P 0 = 0 := by
  rw [← Category.assoc, ← j.comm 1 0, complex_d B P 0, Category.assoc, d_comp, comp_zero]

def productMap (G : ChainComplex D ℕ) (j : G ⟶ complex B P) : cokernel (G.d 1 0) ⟶ P :=
  cokernel.desc (G.d 1 0) (j.f 0 ≫ d B P 0) (productMap_zero B G j)

theorem productMap_π (G : ChainComplex D ℕ) (j : G ⟶ complex B P) :
    j.f 0 ≫ d B P 0 = cokernel.π (G.d 1 0) ≫ productMap B G j :=
  (cokernel.π_desc _ _ _).symm

end Hochschild.Bar

namespace BraidCoinvariants.IndAlgebra
variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
  (X : C) (p : PivotalStructure C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "P" => Bimod.regular (Mon.mk (total X))
local notation "D" => Bimod (Mon.mk (total X)) (Mon.mk (total X))
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
    bimodAbelian Rotation.trace_additive

theorem localInsertion_of_product (S : Submonoid R)
    (G : ChainComplex D ℕ) (j : G ⟶ Bar.complex B P)
    (ins : Bar.Inserts B (indRotation p) G j)
    (hs : ∀ i, ExactAtPoints X S (G.d (i+2) (i+1)) (G.d (i+1) i))
    (split : ∃ (s : S) (v : P ⟶ cokernel (G.d 1 0)),
      v ≫ Bar.productMap B G j = leftScalar X P s.val) :
    LocalInsertion X p S :=
  ⟨G, _, cokernel.π _, j, Bar.productMap B G j, inferInstance,
    Bar.productMap_π B G j, exactAtPoints_cokernel X S _, hs, split, ins⟩

end BraidCoinvariants.IndAlgebra
end CatLib.Frobenius
