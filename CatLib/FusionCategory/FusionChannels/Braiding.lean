/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Category
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Braiding from multiplicity-free channel coefficients

A crossing interchanges two homogeneous vectors and multiplies by the scalar of
their common fusion channel. The two categorical hexagons can therefore be
checked on triples of homogeneous vectors.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace CatLib.FusionChannels

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)

/-- Extend a system of crossing coefficients to all graded spaces by bilinearity. -/
def crossingHom (R : I → I → I → k) (X Y : GradedVec k I) : N.tensor X Y ⟶ N.tensor Y X :=
  hom fun c ↦ N.desc X Y c fun a b ↦ R a b c • (N.pure Y X b a c).flip

/-- On the channel labelled `c`, a crossing scales the transposed pure tensor by `R a b c`. -/
theorem crossingHom_pure (symm : ∀ a b c, N.allows a b c = N.allows b a c)
    (R : I → I → I → k) (X Y : GradedVec k I) (a b c : I) (x : Fiber X a) (y : Fiber Y b) :
    component (N.crossingHom R X Y) c (N.pure X Y a b c x y) = R a b c • N.pure Y X b a c y x := by
  by_cases h : N.allows a b c
  · simp [crossingHom, h]
  · have h' : ¬ N.allows b a c := by rwa [← symm]
    simp [crossingHom, pure, h, h']

/-- A nonzero exchange coefficient on each admissible channel defines an isomorphism.
The inverse uses the reciprocal of the original crossing, with the two inputs reversed. -/
def crossing (symm : ∀ a b c, N.allows a b c = N.allows b a c)
    (R : I → I → I → k) (nonzero : ∀ a b c, N.allows a b c → R a b c ≠ 0)
    (X Y : GradedVec k I) : N.tensor X Y ≅ N.tensor Y X where
  hom := N.crossingHom R X Y
  inv := N.crossingHom (fun b a c ↦ (R a b c)⁻¹) Y X
  hom_inv_id := by
    apply hom_ext
    intro c
    apply N.tensor_ext
    intro a b hab x y
    simp [N.crossingHom_pure symm, smul_smul, nonzero a b c hab]
  inv_hom_id := by
    apply hom_ext
    intro c
    apply N.tensor_ext
    intro b a hba y x
    have hab := (symm a b c).symm ▸ hba
    simp [N.crossingHom_pure symm, smul_smul, nonzero a b c hab]

/-- Naturality of channel-wise exchange, simultaneously in the two graded objects. -/
theorem crossing_naturality (symm : ∀ a b c, N.allows a b c = N.allows b a c)
    (R : I → I → I → k) {X Y X' Y' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y') :
    N.tensorHom f g ≫ N.crossingHom R X' Y' = N.crossingHom R X Y ≫ N.tensorHom g f := by
  apply hom_ext
  intro c
  apply N.tensor_ext
  intro a b _ x y
  simp [N.crossingHom_pure symm]

variable (F : I → I → I → I → I → I → k) (R : I → I → I → k)
variable (symm : ∀ a b c, N.allows a b c = N.allows b a c)
include symm

/-- The channel hexagon implies the forward hexagon for exchange of arbitrary
finite direct sums. The two successive associators sum over the intermediate label. -/
theorem crossing_hexagon_forward
    (α : ∀ X Y Z : GradedVec k I, N.tensor (N.tensor X Y) Z ⟶ N.tensor X (N.tensor Y Z))
    (hα : ∀ X Y Z a b c d i x y z,
      component (α X Y Z) d (N.pure (N.tensor X Y) Z i c d (N.pure X Y a b i x y) z) =
        ∑ j, F a b c d i j • N.pure X (N.tensor Y Z) a j d x (N.pure Y Z b c j y z))
    (hexagon : ∀ a b c d i j, ∑ l, F a b c d i l * R a l d * F b c a d l j =
      R a b i * F b a c d i j * R a c j) (X Y Z : GradedVec k I) :
    α X Y Z ≫ N.crossingHom R X (N.tensor Y Z) ≫ α Y Z X =
      N.tensorHom (N.crossingHom R X Y) (𝟙 Z) ≫ α Y X Z ≫ N.tensorHom (𝟙 Y) (N.crossingHom R X Z) := by
  apply N.leftTriple_hom_ext
  intro a b c d i x y z
  simp only [component_comp, hα, N.crossingHom_pure symm, map_sum, map_smul,
    tensorHom_pure, component_id, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← mul_assoc, hexagon]

/-- The reverse hexagon follows by expanding inverse associators. Their coefficients
are the transposed F entries in an orthogonal gauge. -/
theorem crossing_hexagon_reverse
    (α : ∀ X Y Z : GradedVec k I, N.tensor X (N.tensor Y Z) ⟶ N.tensor (N.tensor X Y) Z)
    (hα : ∀ X Y Z a b c d i x y z,
      component (α X Y Z) d (N.pure X (N.tensor Y Z) a i d x (N.pure Y Z b c i y z)) =
        ∑ j, F a b c d j i • N.pure (N.tensor X Y) Z j c d (N.pure X Y a b j x y) z)
    (hexagon : ∀ a b c d i j, ∑ l, F a b c d l i * R l c d * F c a b d j l =
      R b c i * F a c b d j i * R a c j) (X Y Z : GradedVec k I) :
    α X Y Z ≫ N.crossingHom R (N.tensor X Y) Z ≫ α Z X Y =
      N.tensorHom (𝟙 X) (N.crossingHom R Y Z) ≫ α X Z Y ≫ N.tensorHom (N.crossingHom R X Z) (𝟙 Y) := by
  apply N.rightTriple_hom_ext
  intro a b c d i x y z
  simp only [component_comp, hα, N.crossingHom_pure symm, map_sum, map_smul,
    tensorHom_pure, component_id, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← mul_assoc, hexagon]

end CatLib.FusionChannels

/-! ## The braided category -/

namespace CatLib.FusionChannels.Recoupling

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] {N : FusionChannels I}

/-- Endow the category with the braiding prescribed by its R-symbols. The two
hexagon hypotheses are equalities of scalars for the specified F-symbols. -/
@[instance_reducible] def braided (A : N.Recoupling k)
    (symm : ∀ a b c, N.allows a b c = N.allows b a c)
    (R : I → I → I → k) (nonzero : ∀ a b c, N.allows a b c → R a b c ≠ 0)
    (forward : ∀ a b c d i j, ∑ l, A.F a b c d i l * R a l d * A.F b c a d l j =
      R a b i * A.F b a c d i j * R a c j)
    (reverse : ∀ a b c d i j, ∑ l, A.F a b c d l i * R l c d * A.F c a b d j l =
      R b c i * A.F a c b d j i * R a c j) : BraidedCategory A.Space where
  braiding := N.crossing symm R nonzero
  braiding_naturality_right X _ _ f := N.crossing_naturality symm R (𝟙 X) f
  braiding_naturality_left f Z := N.crossing_naturality symm R f (𝟙 Z)
  hexagon_forward := N.crossing_hexagon_forward A.F R symm (assocHom A) (assocHom_pure A) forward
  hexagon_reverse := N.crossing_hexagon_reverse A.F R symm (assocInv A) (assocInv_pure A) reverse

end CatLib.FusionChannels.Recoupling
