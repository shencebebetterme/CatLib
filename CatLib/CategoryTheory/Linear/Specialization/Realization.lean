/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:34:40 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalScalarExtension

/-! # Realizing a scalar extension by its maps on Hom spaces -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory MonoidalCategory LinearTensorProduct
open Functor.Monoidal Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] linear

variable {K L B C : Type*} [Field K] [Field L] [Algebra K L]
    [Category* B] [Category* C] [Preadditive B] [Preadditive C] [Linear K B] [Linear L C]
    {J : B ⥤ C}
local notation "D" => ScalarExtension K L B

/-- Scalar extension on the Hom spaces of a functor. Its object map may
describe a full subcategory of the target. -/
structure Realizes (K L : Type*) [Field K] [Field L] [Algebra K L]
    {B C : Type*} [Category* B] [Category* C] [Preadditive B] [Preadditive C]
    [Linear K B] [Linear L C] (J : B ⥤ C) where
  hom (X Y : B) : (L ⊗[K] (X ⟶ Y)) ≃ₗ[L] (J.obj X ⟶ J.obj Y)
  map {X Y : B} (f : X ⟶ Y) : hom X Y (1 ⊗ₜ[K] f) = J.map f

namespace Realizes
variable (h : Realizes K L J)

theorem hom_tmul {X Y : B} (a : L) (f : X ⟶ Y) :
    hom h X Y (a ⊗ₜ[K] f) = a • J.map f := by
  rw [show a ⊗ₜ[K] f = a • ((1:L) ⊗ₜ[K] f) by
    change _ = (a * 1) ⊗ₜ[K] f
    rw [mul_one],map_smul,h.map]

def lift : D ⥤ C where
  obj X := J.obj X.right
  map {X Y} f := hom h X.right Y.right f
  map_id X := by
    change hom h _ _ (1 ⊗ₜ[K] 𝟙 X.right) = _
    rw [hom_tmul,one_smul,J.map_id]
  map_comp {X Y Z} f g := by
    induction f using hom_induction with
    | add _ _ i j => rw [Preadditive.add_comp,map_add,map_add,Preadditive.add_comp,i,j]
    | tmul a b =>
      induction g using hom_induction with
      | add _ _ i j => rw [Preadditive.comp_add,map_add,map_add,Preadditive.comp_add,i,j]
      | tmul c d =>
        change L at a c
        change hom h _ _ (((c : L) * (a : L)) ⊗ₜ[K] (b ≫ d)) =
          hom h _ _ (a ⊗ₜ[K] b) ≫ hom h _ _ (c ⊗ₜ[K] d)
        rw [hom_tmul,hom_tmul,hom_tmul,J.map_comp,
          Linear.comp_smul,Linear.smul_comp,mul_smul]

instance : (lift h).Full where
  map_surjective {X Y} := (hom h X.right Y.right).surjective

instance : (lift h).Faithful where
  map_injective {X Y} := (hom h X.right Y.right).injective

instance : (lift h).Additive where
  map_add {X Y} f g := map_add (hom h X.right Y.right) f g

theorem lift_map {X Y : D} (a : L) (f : X.right ⟶ Y.right) :
    (lift h).map (pure (X := X) (Y := Y) a f) = a • J.map f :=
  hom_tmul h a f

instance : (lift h).Linear L where
  map_smul {X Y} f a := map_smul (hom h X.right Y.right) a f

instance [J.EssSurj] : (lift h).EssSurj where
  mem_essImage Y := ⟨(of K L B).obj (J.objPreimage Y),⟨J.objObjPreimageIso Y⟩⟩

variable [MonoidalCategory B] [MonoidalCategory C] [MonoidalPreadditive B]
    [MonoidalPreadditive C] [MonoidalLinear K B] [MonoidalLinear L C]

instance [J.Monoidal] : (lift h).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := εIso J
  μIso := fun X Y => μIso J X.right Y.right
  μIso_hom_natural_left := fun {X Y} f Z => by
    induction f using hom_induction with
    | add _ _ i j => rw [Functor.map_add,MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp,MonoidalPreadditive.add_whiskerRight,Functor.map_add,
        Preadditive.comp_add,i,j]
    | tmul a b =>
      change L at a
      change hom h _ _ (a ⊗ₜ[K] b) ▷ J.obj Z.right ≫ (μIso J _ _).hom =
        _ ≫ hom h _ _ (((a : L) * 1) ⊗ₜ[K] (b ⊗ₘ 𝟙 Z.right))
      rw [mul_one,tensorHom_id,hom_tmul,hom_tmul,MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp,Linear.comp_smul,μIso_hom,μIso_hom,μ_natural_left]
  μIso_hom_natural_right := fun {X Y} Z f => by
    induction f using hom_induction with
    | add _ _ i j => rw [Functor.map_add,MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp,MonoidalPreadditive.whiskerLeft_add,Functor.map_add,
        Preadditive.comp_add,i,j]
    | tmul a b =>
      change L at a
      change J.obj Z.right ◁ hom h _ _ (a ⊗ₜ[K] b) ≫ (μIso J _ _).hom =
        _ ≫ hom h _ _ ((1 * (a : L)) ⊗ₜ[K] (𝟙 Z.right ⊗ₘ b))
      rw [one_mul,id_tensorHom,hom_tmul,hom_tmul,MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp,Linear.comp_smul,μIso_hom,μIso_hom,μ_natural_right]
  associativity := fun X Y Z => by
    change _ ≫ _ ≫ hom h _ _ ((1 : L) ⊗ₜ[K] (α_ X.right Y.right Z.right).hom) = _
    rw [hom_tmul,one_smul]
    exact Functor.LaxMonoidal.associativity J X.right Y.right Z.right
  left_unitality := fun X => by
    change _ = _ ≫ _ ≫ hom h _ _ ((1 : L) ⊗ₜ[K] (λ_ X.right).hom)
    rw [hom_tmul,one_smul]
    exact Functor.LaxMonoidal.left_unitality J X.right
  right_unitality := fun X => by
    change _ = _ ≫ _ ≫ hom h _ _ ((1 : L) ⊗ₜ[K] (ρ_ X.right).hom)
    rw [hom_tmul,one_smul]
    exact Functor.LaxMonoidal.right_unitality J X.right }

instance [BraidedCategory B] [BraidedCategory C] [J.Braided] : (lift h).Braided where
  braided X Y := by
    change μ J X.right Y.right ≫ hom h _ _ ((1:L) ⊗ₜ[K] (β_ X.right Y.right).hom) =
      (β_ (J.obj X.right) (J.obj Y.right)).hom ≫ μ J Y.right X.right
    rw [h.map]
    exact Functor.LaxBraided.braided _ _

end Realizes
end CatLib.ScalarExtension
