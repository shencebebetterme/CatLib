/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:01:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.FusionCategory.Center.Linear

/-!
# Forgetting the central structure after tensor transport

The underlying object of the transported half-braiding is the original
object's image. The identity components form a monoidal comparison of
functors. Linear transport is computed on underlying arrows.

The forgetful comparison and linearity formula are generalized from
Ce Shen's proofs in `CanonicalPreservation` and `RegularFactorization`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]

/-- The comparison with the composite on underlying objects, with
identity components. -/
def mapEquivalenceForgetIso :
    mapEquivalence F ⋙ Center.forget D ≅ Center.forget C ⋙ F :=
  NatIso.ofComponents (fun X => Iso.refl (F.obj X.1)) (fun f =>
    (Category.comp_id (F.map f.f)).trans (Category.id_comp _).symm)

instance : (mapEquivalenceForgetIso F).hom.IsMonoidal := by
  constructor
  · change (𝟙 _ ≫ 𝟙 _ ≫ ε F) ≫ 𝟙 _ = ε F ≫ F.map (𝟙 _)
    simp
  · intro X Y
    change (𝟙 _ ≫ 𝟙 _ ≫ μ F X.1 Y.1) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F _ _ ≫ F.map (𝟙 _)
    simp

theorem mapEquivalence_forget :
    MonoidallyIsomorphic (mapEquivalence F ⋙ Center.forget D) (Center.forget C ⋙ F) :=
  ⟨mapEquivalenceForgetIso F,inferInstance⟩

end

variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]

instance mapEquivalence_linear (F : C ⥤ D)
    [F.Monoidal] [F.IsEquivalence] [F.Linear k] : (mapEquivalence F).Linear k where
  map_smul _ _ := Center.ext _ _ (F.map_smul _ _)

end CatLib.FusionCenter
