/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:26:06 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.RotationObjectIso
public import CatLib.FusionCategory.Indicators.HigherRotationIndicator

/-! # Isomorphism invariance of pivotal rotation

This uses functoriality of the tensor word, as in Ng–Schauenburg,
*Higher Frobenius–Schur indicators for pivotal categories*, §4.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (p : PivotalStructure C) {V W : C}

/-- For `e : V ≅ W`, applying `e` to each output strand conjugates the rotation,
`E ∘ R_V ∘ E⁻¹ = R_W` on the invariant tensors of degree `n+1`. -/
theorem cyclicRotationLinear_conj (e : V ≅ W) (n : ℕ) :
    (Linear.homCongr k (Iso.refl (𝟙_ C)) (tensorPowerCongr e (n+1))).conj
      (cyclicRotationLinear k p V n) = cyclicRotationLinear k p W n := by
  let E := Linear.homCongr k (Iso.refl (𝟙_ C)) (tensorPowerCongr e (n+1))
  let R : TensorWordRotation (𝟙_ C) :=
    ⟨rotateForm p, rotateForm_natural_first p, rotateForm_natural_rest p, rotateForm_tensor p⟩
  have natural (f : 𝟙_ C ⟶ tensorPowerObject V (n+1)) :
      cyclicRotationLinear k p W n (E f) = E (cyclicRotationLinear k p V n f) := by
    change cyclicRotation p W n ((𝟙 _ ≫ f) ≫ _) = (𝟙 _ ≫ _) ≫ _
    simp only [Category.id_comp]
    exact R.block_natural e 1 n (n+1) (by omega) f
  ext f
  obtain ⟨g,rfl⟩ := E.surjective f
  simpa [LinearEquiv.conj_apply, E] using (natural g).symm

/-- Higher indicators depend only on the isomorphism class, `νₙ(V) = νₙ(W)`. -/
theorem cyclicRotationTrace_iso (e : V ≅ W) (n : ℕ) :
    LinearMap.trace k _ (cyclicRotationLinear k p V n) =
      LinearMap.trace k _ (cyclicRotationLinear k p W n) := by
  rw [← cyclicRotationLinear_conj k p e, LinearMap.trace_conj']

end CatLib
