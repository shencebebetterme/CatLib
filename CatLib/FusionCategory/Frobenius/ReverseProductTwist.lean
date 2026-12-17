/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:57:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullFiber
public import CatLib.TensorCategory.Ribbon.Basic

/-! # The balancing of the product with reverse braiding

On a pure pair the balancing is the exterior tensor of the first twist
and the inverse second twist. It extends diagonally to the matrix
model of the Deligne product. Ribbon duality makes its restriction
to the color of a simple object trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FullFiber
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Reverse
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Reversing the braiding inverts the twist. -/
def reverseTwist (t : BraidingTwist C) : @BraidingTwist C _ _ (reverseBraiding C) :=
  @BraidingTwist.mk C _ _ (reverseBraiding C) t.θ.symm (by
    intro X Y
    change t.θ.inv.app (X ⊗ Y) = (doubleBraiding X Y).inv ≫ (t.θ.inv.app X ⊗ₘ t.θ.inv.app Y)
    apply (cancel_epi (t.θ.hom.app (X ⊗ Y))).mp
    have hn := t.θ.hom.naturality (doubleBraiding X Y).inv
    simp only [Functor.id_map, Functor.id_obj] at hn
    rw [Iso.hom_inv_id_app, ← Category.assoc, ← hn]
    simp only [Functor.id_obj, t.tensor, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom,
      Iso.hom_inv_id_app, tensorHom_id, id_whiskerRight])

end Reverse

section Pairs
open LinearTensorProduct
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]

abbrev pairBraid : BraidedCategory (LinearTensorProduct k C D) := inferInstance

/-- Componentwise balancing of the linear tensor product. -/
def pairTwist (t : BraidingTwist C) (s : BraidingTwist D) :
    BraidingTwist (LinearTensorProduct k C D) where
  θ := NatIso.ofComponents
    (fun X ↦ pureIso (t.θ.app X.left) (s.θ.app X.right)) (by
      intro X Y f
      induction f using hom_induction with
      | tmul a b =>
        change (a ≫ t.θ.hom.app Y.left) ⊗ₜ[k] (b ≫ s.θ.hom.app Y.right) =
          (t.θ.hom.app X.left ≫ a) ⊗ₜ[k] (s.θ.hom.app X.right ≫ b)
        exact congrArg₂ (TensorProduct.tmul k) (t.θ.hom.naturality a) (s.θ.hom.naturality b)
      | add _ _ ih jh =>
        simp only [Functor.id_map, Preadditive.add_comp, Preadditive.comp_add] at *
        rw [ih, jh])
  tensor X Y := by
    change t.θ.hom.app (X.left ⊗ Y.left) ⊗ₜ[k] s.θ.hom.app (X.right ⊗ Y.right) = _
    rw [t.tensor, s.tensor]
    rfl

end Pairs

section Matrices
open AdditiveEnvelope
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C]

/-- Extend the balancing to finite families by diagonal matrices. -/
def matrixTwist (t : BraidingTwist C) : BraidingTwist (Mat_ C) where
  θ := NatIso.ofComponents
    (fun M ↦ reindexIso (Equiv.refl M.ι) (fun i ↦ t.θ.app (M.X i))) (by
      intro M N f
      funext i j
      exact (comp_reindexMap_apply f (Equiv.refl N.ι) (fun j ↦ t.θ.hom.app (N.X j)) i j).trans
        ((t.θ.hom.naturality (f i j)).trans
          (reindexMap_comp_apply (Equiv.refl M.ι) (fun i ↦ t.θ.hom.app (M.X i)) f i j).symm))
  tensor M N := by
    change reindexMap (M := tensorFamily M N) (N := tensorFamily M N)
      (Equiv.refl _) (fun i ↦ t.θ.hom.app (M.X i.1 ⊗ N.X i.2)) =
      (reindexMap (M := tensorFamily M N) (N := tensorFamily N M)
        (Equiv.prodComm M.ι N.ι) (fun i ↦ (β_ (M.X i.1) (N.X i.2)).hom) ≫
      reindexMap (M := tensorFamily N M) (N := tensorFamily M N)
        (Equiv.prodComm N.ι M.ι) (fun i ↦ (β_ (N.X i.1) (M.X i.2)).hom)) ≫
      kronecker (M := M) (N := M) (P := N) (Q := N)
        (reindexMap (Equiv.refl M.ι) (fun i ↦ t.θ.hom.app (M.X i)))
        (reindexMap (Equiv.refl N.ι) (fun i ↦ t.θ.hom.app (N.X i)))
    rw [kronecker_reindex, reindexMap_comp, reindexMap_comp]
    refine reindexMap_congr (fun _ ↦ rfl) (fun i ↦ ?_)
    exact (Category.comp_id _).trans (t.tensor (M.X i.1) (N.X i.2))

theorem matrixTwist_singleton (t : BraidingTwist C) (A : C) (h : t.θ.hom.app A = 𝟙 A) :
    (matrixTwist t).θ.hom.app ((Mat_.embedding C).obj A) = 𝟙 _ := by
  rw [id_eq_reindex]
  change reindexMap (M := (Mat_.embedding C).obj A) (N := (Mat_.embedding C).obj A)
    (Equiv.refl _) (fun _ ↦ t.θ.hom.app A) = _
  rw [h]
  rfl

end Matrices

section Product
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
universe u
variable (k : Type u) [Field k] [IsAlgClosed k]
    (M : Type (u+1)) [Category.{u} M] [BraidedFusionCategory k M] (r : RibbonStructure M)

local notation "L" => LinearTensorProduct k M M
local notation "P" => FusionProduct k M M

abbrev reversePairBraid : BraidedCategory L :=
  @pairBraid k _ M M _ _ _
    (@BraidedFusionCategory.ofExisting k _ M _ _ (reverseBraiding M))

/-- The twist on the linear tensor product before taking the additive envelope. -/
def reversePairTwist : @BraidingTwist L _ _ (reversePairBraid k M) :=
  @pairTwist k _ M M _ _ _
    (@BraidedFusionCategory.ofExisting k _ M _ _ (reverseBraiding M))
    r.toBraidingTwist (@reverseTwist M _ _ _ r.toBraidingTwist)

/-- The twist of the product with reverse braiding on the second copy. -/
def reverseProductTwist : BraidingTwist P :=
  @matrixTwist L _ _ _ _ (reversePairBraid k M) (reversePairTwist k M r)

private theorem scalar_pair (X : M) [Simple X] :
    r.θ.hom.app X ⊗ₜ[k] r.θ.inv.app (Xᘁ : M) = 𝟙 X ⊗ₜ[k] 𝟙 (Xᘁ : M) := by
  obtain ⟨a,h⟩ := (split_of_isAlgClosed M k X).2 (End.of (r.θ.hom.app X))
  have hx : r.θ.hom.app X = a • 𝟙 X := by
    simpa [Algebra.algebraMap_eq_smul_one] using (congrArg End.asHom h).symm
  have hy : r.θ.hom.app (Xᘁ : M) = a • 𝟙 (Xᘁ : M) := by
    rw [← r.ribbon X, hx]
    simp [rightAdjointMate]
  have he : a • r.θ.inv.app (Xᘁ : M) = 𝟙 (Xᘁ : M) := by
    have h' := r.θ.hom_inv_id_app (Xᘁ : M)
    simpa only [Functor.id_obj, hy, Linear.smul_comp, Category.id_comp] using h'
  rw [hx, TensorProduct.smul_tmul, he]

/-- The two factors of a diagonal color have opposite twists. -/
theorem reverseProductTwist_color (i : SimpleClass M) :
    (reverseProductTwist k M r).θ.hom.app (color k (ofFusion k M M) i) = 𝟙 _ := by
  let X : L := ⟨i.rep, (i.repᘁ : M)⟩
  let a : color k (ofFusion k M M) i ≅ (Mat_.embedding L).obj X :=
    (ofFusionExteriorIso k M M).app (i.rep, (i.repᘁ : M))
  have h : (reverseProductTwist k M r).θ.hom.app ((Mat_.embedding L).obj X) = 𝟙 _ :=
    @matrixTwist_singleton L _ _ _ _ (reversePairBraid k M)
      (reversePairTwist k M r) X (scalar_pair k M r i.rep)
  apply (cancel_mono a.hom).mp
  simpa only [Functor.id_obj, Functor.id_map, h, Category.comp_id, Category.id_comp]
    using ((reverseProductTwist k M r).θ.hom.naturality a.hom).symm

/-- The degree-one object of all colors has trivial twist. -/
theorem reverseProductTwist_colors [Fintype (SimpleClass M)] :
    (reverseProductTwist k M r).θ.hom.app (⨁ color k (ofFusion k M M)) = 𝟙 _ := by
  apply biproduct.hom_ext'
  intro i
  simpa only [Functor.id_obj, Functor.id_map, reverseProductTwist_color k M r,
    Category.id_comp, Category.comp_id] using
    (reverseProductTwist k M r).θ.hom.naturality (biproduct.ι (color k (ofFusion k M M)) i)

end Product

end CatLib.Frobenius.FullFiber
