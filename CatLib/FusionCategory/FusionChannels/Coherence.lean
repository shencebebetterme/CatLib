/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Associator

/-! # Categorical associativity for fusion channels

The identities on matrices extend to diagrams on arbitrary graded spaces
because homogeneous pure tensors span each iterated tensor product.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory
namespace CatLib.FusionChannels
variable {I k : Type z} [Fintype I] [DecidableEq I] [Field k] {N : FusionChannels I}
variable (A : N.Recoupling k)

/-- In an orthogonal gauge, the transpose undoes recoupling on every channel. -/
def associator (X Y Z : GradedVec k I) : N.tensor (N.tensor X Y) Z ≅ N.tensor X (N.tensor Y Z) where
  hom := assocHom A X Y Z
  inv := assocInv A X Y Z
  hom_inv_id := by
    apply N.leftTriple_hom_ext
    intro a b c d i x y z
    simp only [component_comp, component_id, assocHom_pure, assocInv_pure, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, A.rows]
    by_cases h : N.allows a b i ∧ N.allows i c d
    · simp [h.1, h.2, ite_smul]
    · rcases not_and_or.mp h with hi | hd <;> simp [pure, *]
  inv_hom_id := by
    apply N.rightTriple_hom_ext
    intro a b c d i x y z
    simp only [component_comp, component_id, assocHom_pure, assocInv_pure, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, A.columns]
    by_cases h : N.allows b c i ∧ N.allows a i d
    · simp [h.1, h.2, ite_smul]
    · rcases not_and_or.mp h with hi | hd <;> simp [pure, *]

/-- Recoupling commutes with changing the three graded vector spaces by linear maps. -/
theorem associator_naturality {X Y Z X' Y' Z' : GradedVec k I}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    N.tensorHom (N.tensorHom f g) h ≫ assocHom A X' Y' Z' =
      assocHom A X Y Z ≫ N.tensorHom f (N.tensorHom g h) := by
  apply N.leftTriple_hom_ext
  intro a b c d i x y z
  simp [assocHom_pure]

/-- Maps on fourfold tensors agree when they agree on each left-associated tree. -/
theorem fourfold_hom_ext (W X Y Z : GradedVec k I) {V : GradedVec k I}
    {f g : N.tensor (N.tensor (N.tensor W X) Y) Z ⟶ V}
    (h : ∀ a b c d e i j (w : Fiber W a) (x : Fiber X b) (y : Fiber Y c) (z : Fiber Z d),
      component f e (N.pure _ Z j d e (N.pure _ Y i c j (N.pure W X a b i w x) y) z) =
      component g e (N.pure _ Z j d e (N.pure _ Y i c j (N.pure W X a b i w x) y) z)) : f = g := by
  apply N.leftTriple_hom_ext
  intro i c d e j wx y z
  let insert := ((N.pure _ Z j d e).flip z).comp ((N.pure (N.tensor W X) Y i c j).flip y)
  have eq : (component f e).comp insert = (component g e).comp insert :=
    N.tensor_ext W X i fun a b _ w x ↦ h a b c d e i j w x y z
  exact DFunLike.congr_fun eq wx

/-- The pentagon of graded maps is the matrix pentagon on the intermediate labels. -/
theorem associator_pentagon (W X Y Z : GradedVec k I) :
    N.tensorHom (assocHom A W X Y) (𝟙 Z) ≫ assocHom A W (N.tensor X Y) Z ≫
      N.tensorHom (𝟙 W) (assocHom A X Y Z) =
    assocHom A (N.tensor W X) Y Z ≫ assocHom A W X (N.tensor Y Z) := by
  apply fourfold_hom_ext
  intro a b c d e i j w x y z
  simp only [component_comp, tensorHom_pure, component_id, assocHom_pure, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← mul_assoc, A.pentagon]

end CatLib.FusionChannels
