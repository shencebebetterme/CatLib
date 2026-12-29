/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:37:27 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FreeGram
public import CatLib.FusionCategory.Dimension.ReverseTensor
public import CatLib.FusionCategory.BimoduleFusion

/-! # Transporting the free Gram criterion to the category of bimodules -/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory Limits MonoidalOpposite
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (A : Mon C)
local notation "D" => DualModuleCategory C (RightModules A.X) k


theorem simple_bimodule_of_free_gram [Simple (RightModules.regular A.X)]
    (sep : IsSeparableAlgebraObject A.X)
    {J : Type*} [Fintype J] (X : J → C) (a : J → ℤ) (b : ℤ)
    (gram : b^2 + (∑ j, ∑ l, a j * a l *
        (Module.finrank k (X j ⟶ A.X ⊗ (X l ⊗ A.X)) : ℤ)) +
        2*b * ∑ j, a j * (Module.finrank k (X j ⟶ A.X) : ℤ) = 1)
    {d : ℝ} (dim : (b : ℝ) + ∑ j, (a j : ℝ) * (fusionFPDim k A.X * fusionFPDim k (X j)) = d)
    (pos : 0 < d) :
    letI : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
    let irr := RightModules.indecomposable_of_simple_regular A.X
      (RightModules.semisimple_of_fusion k sep) (inferInstance)
    letI := bimoduleFusion k A sep irr
    letI := (bimoduleFusion k A sep irr).rigid
    ∃ i : SimpleClass (Bimod A A), fusionFPDim k i.rep = d := by
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  have irr := RightModules.indecomposable_of_simple_regular A.X
    (RightModules.semisimple_of_fusion k sep) (inferInstance)
  let := algebraModuleFusion k A sep irr
  let := (algebraModuleFusion k A sep irr).rigid
  let := FusionCategory.reverseTensor (C:=D) (k:=k)
  let := (FusionCategory.reverseTensor (C:=D) (k:=k)).rigid
  let := bimoduleFusion k A sep irr
  let := (bimoduleFusion k A sep irr).rigid
  let := (bimoduleFusion k A sep irr).monoidalPreadditive
  let E := bimoduleDualReverseEquivalence k A
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let H := E.trans (unmopEquiv (D))
  obtain ⟨i,hi⟩ := simple_of_free_gram k A sep X a b gram dim pos
  obtain ⟨j,rfl⟩ := (SimpleClass.equivOfEquivalence H).surjective i
  refine ⟨j,?_⟩
  have eq : fusionFPDim k (H.functor.obj j.rep) = d :=
    (fusionFPDim_iso k (SimpleClass.mapRepIso H.functor j)).symm.trans hi
  have m := fusionFPDim_map k E.functor (fun Y Z => (Functor.Monoidal.μIso E.functor Y Z).symm)
    (Functor.Monoidal.εIso E.functor).symm j.rep
  exact m.symm.trans ((fusionFPDim_reverse k (E.functor.obj j.rep)).trans eq)

end CatLib.DualModuleCategory
