/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.EvenPart
public import CatLib.FusionCategory.ModularHeight.OddProjection

/-! # Theorem D, the two eigenspaces of the twist

Both eigenspaces are exhibited by splittings of their projectors.
The odd projector splits in the category of right modules over the
even part. The displayed functor preserves the chosen spherical pivots.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits FusionCenter ModularHeight
open BalancedCover IntrinsicSphericalization RightModules
open scoped CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (nd : IsMugerNondegenerate C)

include h nd in
/-- Theorem D. The even algebra, its spherical equivalence and the local dimension. -/
theorem theorem_D_even (hne : r.θ.hom.app A ≠ 𝟙 A) :
    ∃ (B : C) (_ : MonObj B) (i : B ⟶ A) (_ : IsMonHom i)
      (hB : IsConnectedEtaleAlgebraObject ℂ B),
      r.θ.hom.app B = 𝟙 B ∧
      (∃ q : A ⟶ B, i ≫ q = 𝟙 B ∧ q ≫ i = (2 : ℂ)⁻¹ • (𝟙 _ + r.θ.hom.app A)) ∧
      (letI := LocalModules.braidedFusion ℂ B hB
       letI := (LocalModules.braidedFusion ℂ B hB).rigid
       IsLagrangianAlgebra ℂ A → fusionGlobalFPDim (C := LocalModules B) ℂ = 4) ∧
      (letI := negativeFusion ℂ B hB
       letI := negativeFusion ℂ A h
       letI := SimpleClass.fintype ℂ (RightModules A)
       let M := ofAction ((RightModuleObject.regular A).restrict i)
       ∃ (N : RightModules B) (p : PivotalStructure (RightModules B)),
         p.IsSpherical ∧ PivotalDescent.Induces (ModularHeight.lift B hB) r.toBraidingTwist p ∧
         pivotalDimension ℂ p N = -1 ∧ r.θ.hom.app N.A = -𝟙 _ ∧
         (∃ (j : N ⟶ M) (q : M ⟶ N), j ≫ q = 𝟙 N ∧
           (q ≫ j).f = (2 : ℂ)⁻¹ • (𝟙 _ - r.θ.hom.app A)) ∧
         ∃ L : RightModules B ⥤ Cover (RightModules A),
           L.Additive ∧ L.Linear ℂ ∧ L.IsEquivalence ∧
           Nonempty (L.obj N ≅ signObject (RightModules A)) ∧ ∃ _ : L.Monoidal, ∀ X,
             L.map (p.iso.hom.app X) ≫ (Frobenius.PivotalTransport.doubleComparison L X).hom =
               (coverPivotal (RightModules A)).iso.hom.app (L.obj X)) := by
  obtain ⟨B,b,i,hi,hB,pos,fixed,lag,odd⟩ := exists_even A h r nd hne
  let := negativeFusion ℂ B hB
  let := negativeFusion ℂ A h
  let := SimpleClass.fintype ℂ (RightModules A)
  obtain ⟨N,p,hs,induced,dim,⟨sq⟩,⟨sum⟩,neg⟩ := odd
  exact ⟨B,b,i,hi,hB,pos,fixed,lag,N,p,hs,induced,dim,neg,
    odd_projection (rightModuleMonad B).forget r.θ.hom sum pos neg,
    even_equivalence i hB h N p hs dim sq sum⟩

end CatLib.PivotalHeight
