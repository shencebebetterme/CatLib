/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:28:53 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Extension
public import CatLib.FusionCategory.Sphericalization.NegativeFiber
public import CatLib.TensorCategory.Condensation.Extensions

/-! # Recognizing sphericalization by extension of scalars

Over the even algebra the restricted regular module splits into the
unit and an invertible object of dimension minus one. Tensoring with
this module computes restriction after induction.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits FusionCenter BalancedCover IntrinsicSphericalization RightModules
open scoped CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    {A B : C} [MonObj A] [MonObj B]

/-- The spherical equivalence lifts induction and sends the odd summand to the sign. -/
theorem even_equivalence (i : B ⟶ A) [IsMonHom i]
    (hB : IsConnectedEtaleAlgebraObject ℂ B) (hA : IsConnectedEtaleAlgebraObject ℂ A) :
    letI := negativeFusion ℂ B hB
    letI := negativeFusion ℂ A hA
    letI := SimpleClass.fintype ℂ (RightModules A)
    let M := ofAction ((RightModuleObject.regular A).restrict i)
    ∀ (N : RightModules B) (p : PivotalStructure (RightModules B)), p.IsSpherical →
      pivotalDimension ℂ p N = -1 → (N ⊗ N ≅ 𝟙_ _) → (M ≅ (𝟙_ _) ⊞ N) →
      ∃ L : RightModules B ⥤ Cover (RightModules A),
        L.Additive ∧ L.Linear ℂ ∧ L.IsEquivalence ∧
        Nonempty (L.obj N ≅ signObject (RightModules A)) ∧ ∃ _ : L.Monoidal, ∀ X,
          L.map (p.iso.hom.app X) ≫ (Frobenius.PivotalTransport.doubleComparison L X).hom =
            (coverPivotal (RightModules A)).iso.hom.app (L.obj X) := by
  let := negativeFusion ℂ B hB
  let := negativeFusion ℂ A hA
  let := SimpleClass.fintype ℂ (RightModules A)
  intro M N p hs neg sq sum
  obtain ⟨F,add,lin,⟨mon⟩,⟨a⟩,proj⟩ := exists_extension i hB hA
  let : (restrictScalars i).Faithful := ⟨fun h => (rightModuleMonad A).forget.map_injective
    (congrArg (rightModuleMonad B).forget.map h)⟩
  exact NegativeFiber.exists_equivalence a p hs N neg sq fun X =>
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft X)
    (proj X).some ≪≫ whiskerLeftIso X sum ≪≫
      (tensorLeft X).mapBiprod (𝟙_ (RightModules B)) N ≪≫ biprod.mapIso (ρ_ X) (Iso.refl _)

end CatLib.ModularHeight
