/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:06:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Stack

/-! # The opmonoidal centralizer of a monad -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : Monad C} (P : Centralizer T.toFunctor)
local notation "F" => T.toFunctor
local notation "Z₀" => fun X => Universal.obj (P X)

def counit : (Z₀) (𝟙_ C) ⟶ 𝟙_ C := (P _).desc (emptyPass T)
def delta (X Y : C) : (Z₀) (X ⊗ Y) ⟶ (Z₀) X ⊗ (Z₀) Y :=
  (P _).desc (stack (T := T) (P X).part (P Y).part)

@[reassoc]
theorem counit_spec (A : C) :
    (P (𝟙_ C)).part.app A ≫ T.obj A ◁ P.counit = (emptyPass T).app A := (P _).fac _ A

@[reassoc]
theorem delta_spec (X Y A : C) :
    (P (X ⊗ Y)).part.app A ≫ T.obj A ◁ P.delta X Y =
      (stack (T := T) (P X).part (P Y).part).app A := (P _).fac _ A

theorem delta_natural {X Y U V : C} (f : X ⟶ U) (g : Y ⟶ V) :
    P.delta X Y ≫ (P.map f ⊗ₘ P.map g) = P.map (f ⊗ₘ g) ≫ P.delta U V := by
  apply (P _).hom_ext
  intro A
  rw [whiskerLeft_comp,whiskerLeft_comp,P.delta_spec_assoc,P.natural_assoc,P.delta_spec]
  exact (stack_natural (T := T) f g _ _ (fun W => (P.natural f W).symm)
    (fun W => (P.natural g W).symm) A).symm

@[reassoc]
theorem delta_post (X Y A : C) {U V : C} (f : (Z₀) X ⟶ U) (g : (Z₀) Y ⟶ V) :
    (P (X ⊗ Y)).part.app A ≫ T.obj A ◁ P.delta X Y ≫ T.obj A ◁ (f ⊗ₘ g) =
      (stack (T := T) ((P X).part.post f) ((P Y).part.post g)).app A := by
  rw [P.delta_spec_assoc,stack_post,Family.post_app]

theorem post_delta (X Y : C) :
    (P (X ⊗ Y)).part.post (P.delta X Y) = stack (T := T) (P X).part (P Y).part :=
  NatTrans.ext (funext (P.delta_spec X Y))

theorem post_counit : (P (𝟙_ C)).part.post P.counit = emptyPass T :=
  NatTrans.ext (funext P.counit_spec)

theorem post_id (X : C) : (P X).part.post (𝟙 _) = (P X).part := by ext; simp

theorem delta_assoc (X Y W : C) :
    P.delta (X ⊗ Y) W ≫ P.delta X Y ▷ (Z₀) W ≫ (α_ _ _ _).hom =
      P.map (α_ X Y W).hom ≫ P.delta X (Y ⊗ W) ≫ (Z₀) X ◁ P.delta Y W := by
  apply (P _).hom_ext
  intro A
  simp only [whiskerLeft_comp]
  erw [P.natural_assoc,← tensorHom_id (P.delta X Y),← id_tensorHom (P X).obj (P.delta Y W),
    P.delta_post_assoc,P.delta_post,P.post_delta,P.post_delta,P.post_id,P.post_id]
  exact stack_assoc (T := T) _ _ _ _

theorem delta_left (X : C) :
    P.delta (𝟙_ C) X ≫ P.counit ▷ (Z₀) X ≫ (λ_ _).hom = P.map (λ_ X).hom := by
  apply (P _).hom_ext
  intro A
  simp only [whiskerLeft_comp]
  erw [P.natural,← tensorHom_id P.counit,P.delta_post_assoc,P.post_counit,P.post_id]
  exact stack_left (T := T) _ _

theorem delta_right (X : C) :
    P.delta X (𝟙_ C) ≫ (Z₀) X ◁ P.counit ≫ (ρ_ _).hom = P.map (ρ_ X).hom := by
  apply (P _).hom_ext
  intro A
  simp only [whiskerLeft_comp]
  erw [P.natural,← id_tensorHom (P X).obj P.counit,P.delta_post_assoc,P.post_counit,P.post_id]
  exact stack_right (T := T) _ _

@[instance_reducible]
def comonoidal : P.functor.OplaxMonoidal where
  δ := P.delta
  η := P.counit
  δ_natural_left f Y := by
    simpa [functor,show P.map (𝟙 Y) = 𝟙 _ from P.functor.map_id _] using P.delta_natural f (𝟙 Y)
  δ_natural_right X f := by
    simpa [functor,show P.map (𝟙 X) = 𝟙 _ from P.functor.map_id _] using P.delta_natural (𝟙 X) f
  oplax_associativity := P.delta_assoc
  oplax_left_unitality X := by
    apply (cancel_mono (λ_ ((Z₀) X)).hom).mp
    erw [assoc,assoc,P.delta_left,Iso.inv_hom_id]
    exact (P.functor.mapIso (λ_ X)).inv_hom_id.symm
  oplax_right_unitality X := by
    apply (cancel_mono (ρ_ ((Z₀) X)).hom).mp
    erw [assoc,assoc,P.delta_right,Iso.inv_hom_id]
    exact (P.functor.mapIso (ρ_ X)).inv_hom_id.symm

end Centralizer
end CatLib.HopfDouble
