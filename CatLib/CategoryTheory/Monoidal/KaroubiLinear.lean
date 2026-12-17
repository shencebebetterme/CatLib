/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:24:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.KaroubiTensor

/-! # Linear structure on the Karoubi envelope -/

@[expose] public section
noncomputable section
namespace CatLib.KaroubiTensor
open CategoryTheory Idempotents MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] (k : Type*) [Semiring k] [Linear k C]

instance : Linear k (Karoubi C) where
  homModule X Y := by
    letI : SMul k (X ⟶ Y) := ⟨fun r f => ⟨r • f.f, by
      rw [Linear.smul_comp, Linear.comp_smul, f.comm]⟩⟩
    exact Function.Injective.module k (Karoubi.inclusionHom X Y)
      (fun _ _ h => Karoubi.hom_ext _ _ h) fun _ _ => rfl
  smul_comp _ _ _ r f g := Karoubi.hom_ext _ _ (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := Karoubi.hom_ext _ _ (Linear.comp_smul _ _ _ f.f r g.f)

instance : (toKaroubi C).Linear k where
  map_smul := by intros; rfl

variable [MonoidalCategory C] [MonoidalPreadditive C]

instance : MonoidalPreadditive (Karoubi C) where
  whiskerLeft_zero := by
    intro X Y Z
    exact Karoubi.hom_ext _ _ (MonoidalPreadditive.tensor_zero X.p)
  zero_whiskerRight := by
    intro X Y Z
    exact Karoubi.hom_ext _ _ (MonoidalPreadditive.zero_tensor X.p)
  whiskerLeft_add {X Y Z} f g :=
    Karoubi.hom_ext _ _ (MonoidalPreadditive.tensor_add X.p f.f g.f)
  add_whiskerRight {X Y Z} f g :=
    Karoubi.hom_ext _ _ (MonoidalPreadditive.add_tensor f.f g.f X.p)

instance [MonoidalLinear k C] : MonoidalLinear k (Karoubi C) where
  whiskerLeft_smul X _ _ r f := by
    apply Karoubi.hom_ext
    change X.p ⊗ₘ (r • f.f) = r • (X.p ⊗ₘ f.f)
    simp [tensorHom_def]
  smul_whiskerRight r _ _ f X := by
    apply Karoubi.hom_ext
    change (r • f.f) ⊗ₘ X.p = r • (f.f ⊗ₘ X.p)
    simp [tensorHom_def]

end CatLib.KaroubiTensor
