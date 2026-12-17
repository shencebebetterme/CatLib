/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:46:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TwistSlide

/-! # Complementary twists in the reverse-braided product -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FullFiber
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

section Pairs
open LinearTensorProduct
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]

theorem pair_slides {t : BraidingTwist C} {s : BraidingTwist D}
    (ht : Slides t) (hs : Slides s) : Slides (pairTwist k t s) := by
  intro X Y f
  induction f using hom_induction with
  | add a b ha hb => rw [Preadditive.add_comp, Preadditive.add_comp, ha, hb]
  | tmul a b =>
    change (a ≫ (t.θ.hom.app X.left ⊗ₘ 𝟙 Y.left)) ⊗ₜ[k]
        (b ≫ (s.θ.hom.app X.right ⊗ₘ 𝟙 Y.right)) =
      (a ≫ (𝟙 X.left ⊗ₘ t.θ.hom.app Y.left)) ⊗ₜ[k]
        (b ≫ (𝟙 X.right ⊗ₘ s.θ.hom.app Y.right))
    simp only [tensorHom_id, id_tensorHom]
    exact congrArg₂ (TensorProduct.tmul k) (ht _ _ a) (hs _ _ b)

end Pairs

section Matrix
open AdditiveEnvelope
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C]

theorem matrix_slides {t : BraidingTwist C} (ht : Slides t) :
    Slides (matrixTwist t) := by
  intro M N f
  change f ≫ kronecker (M := M) (N := M) (P := N) (Q := N)
      (reindexMap (Equiv.refl M.ι) (fun i => t.θ.hom.app (M.X i))) (𝟙 N) =
    f ≫ kronecker (M := M) (N := M) (P := N) (Q := N) (𝟙 M)
      (reindexMap (Equiv.refl N.ι) (fun i => t.θ.hom.app (N.X i)))
  rw [id_eq_reindex N, id_eq_reindex M, kronecker_reindex, kronecker_reindex]
  funext i j
  have l := comp_reindexMap_apply (M := 𝟙_ (Mat_ C)) (N := tensorFamily M N)
    (K := tensorFamily M N) f (Equiv.refl _) (fun x =>
      t.θ.hom.app (M.X x.1) ⊗ₘ 𝟙 (N.X x.2)) i j
  have r := comp_reindexMap_apply (M := 𝟙_ (Mat_ C)) (N := tensorFamily M N)
    (K := tensorFamily M N) f (Equiv.refl _) (fun x =>
      𝟙 (M.X x.1) ⊗ₘ t.θ.hom.app (N.X x.2)) i j
  refine l.trans (Eq.trans ?_ r.symm)
  simp only [tensorHom_id, id_tensorHom]
  exact ht _ _ (f i j)

end Matrix

attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
universe u
variable (k : Type u) [Field k] [IsAlgClosed k]
    (M : Type (u+1)) [Category.{u} M] [BraidedFusionCategory k M] (r : RibbonStructure M)

theorem product_slides : Slides (reverseProductTwist k M r) :=
  @matrix_slides (LinearTensorProduct k M M) _ _ _ _ (reversePairBraid k M)
    (reversePairTwist k M r)
    (@pair_slides k _ M M _ _ _ (@BraidedFusionCategory.ofExisting k _ M _ _ (reverseBraiding M))
      r.toBraidingTwist (@reverseTwist M _ _ _ r.toBraidingTwist) (ribbon_slides r)
      (@Slides.reverse M _ _ _ r.toBraidingTwist (ribbon_slides r)))

end CatLib.Frobenius.FullFiber
