/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Monoidal functors into the category of local modules over a commutative algebra.
-/
public import CatLib.TensorCategory.LocalModule.Braided

@[expose] public section
/-!
# Monoidal functors to local modules

Let `B` be a commutative algebra in a braided monoidal category `D`. A functor `G` from a monoidal
category to the local modules over `B` is monoidal if its composite with the forgetful functor is lax
monoidal in a way that exhibits `G (X ⊗ Y)` as the tensor product over `B` of `G X` and `G Y`, and
the image of the unit as `B`.

* `CatLib.LocalModules.IsLaxLift` is this condition.
* `CatLib.LocalModules.IsLaxLift.coreMonoidal` is the monoidal structure.
* `CatLib.LocalModules.IsLaxLift.braided` is its braided structure if the comparisons are compatible with
  the braidings.
-/

universe v₁ u₁ v u

open CategoryTheory MonoidalCategory BraidedCategory Limits CatLib.TensorCategory

namespace CatLib.LocalModules
set_option backward.isDefEq.respectTransparency false
open CatLib.TensorCategory

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
variable {B : D} [MonObj B]
variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]

omit [MonoidalCategory D] [BraidedCategory D] in
/-- Two epimorphisms that factor through each other have isomorphic targets. -/
theorem isIso_of_epi {P X Y : D} (p : P ⟶ X) (q : P ⟶ Y) [Epi p] [Epi q] {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : p ≫ f = q) (hg : q ≫ g = p) : IsIso f :=
  ⟨g, by rw [← cancel_epi p, reassoc_of% hf, hg, Category.comp_id],
    by rw [← cancel_epi q, reassoc_of% hg, hf, Category.comp_id]⟩

section Comparison

variable (G : E ⥤ LocalModules B) [(G ⋙ LocalModules.forget B).LaxMonoidal]

/-- The unit comparison of the composite with the forgetful functor. -/
def compOne : 𝟙_ D ⟶ (G.obj (𝟙_ E)).obj.A :=
  Functor.LaxMonoidal.ε (G ⋙ LocalModules.forget B)

/-- The tensor comparison of the composite with the forgetful functor. -/
def compTensor (X Y : E) : (G.obj X).obj.A ⊗ (G.obj Y).obj.A ⟶ (G.obj (X ⊗ Y)).obj.A :=
  Functor.LaxMonoidal.μ (G ⋙ LocalModules.forget B) X Y

@[reassoc]
theorem compTensor_natural_left {X X' : E} (f : X ⟶ X') (Y : E) :
    (G.map f).hom.f ▷ (G.obj Y).obj.A ≫ compTensor G X' Y = compTensor G X Y ≫ (G.map (f ▷ Y)).hom.f :=
  Functor.LaxMonoidal.μ_natural_left (F := G ⋙ LocalModules.forget B) f Y

@[reassoc]
theorem compTensor_natural_right (X : E) {Y Y' : E} (f : Y ⟶ Y') :
    (G.obj X).obj.A ◁ (G.map f).hom.f ≫ compTensor G X Y' = compTensor G X Y ≫ (G.map (X ◁ f)).hom.f :=
  Functor.LaxMonoidal.μ_natural_right (F := G ⋙ LocalModules.forget B) X f

@[reassoc]
theorem compTensor_associativity (X Y Z : E) :
    compTensor G X Y ▷ (G.obj Z).obj.A ≫ compTensor G (X ⊗ Y) Z ≫ (G.map (α_ X Y Z).hom).hom.f =
      (α_ (G.obj X).obj.A (G.obj Y).obj.A (G.obj Z).obj.A).hom ≫
        (G.obj X).obj.A ◁ compTensor G Y Z ≫ compTensor G X (Y ⊗ Z) :=
  Functor.LaxMonoidal.associativity (F := G ⋙ LocalModules.forget B) X Y Z

@[reassoc]
theorem compTensor_left_unitality (X : E) :
    compOne G ▷ (G.obj X).obj.A ≫ compTensor G (𝟙_ E) X ≫ (G.map (λ_ X).hom).hom.f =
      (λ_ (G.obj X).obj.A).hom :=
  (Functor.LaxMonoidal.left_unitality (F := G ⋙ LocalModules.forget B) X).symm

@[reassoc]
theorem compTensor_right_unitality (X : E) :
    (G.obj X).obj.A ◁ compOne G ≫ compTensor G X (𝟙_ E) ≫ (G.map (ρ_ X).hom).hom.f =
      (ρ_ (G.obj X).obj.A).hom :=
  (Functor.LaxMonoidal.right_unitality (F := G ⋙ LocalModules.forget B) X).symm

/-- The morphism of modules from `B` to `G 𝟙` given by the unit comparison. -/
def unitHom : B ⟶ (G.obj (𝟙_ E)).obj.A :=
  (λ_ B).inv ≫ compOne G ▷ B ≫ (G.obj (𝟙_ E)).obj.a

/-- The unit of `B` is sent to the unit comparison. -/
@[reassoc]
theorem one_unitHom : (MonObj.one : 𝟙_ D ⟶ B) ≫ unitHom G = compOne G := by
  rw [unitHom, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, (G.obj (𝟙_ E)).act_one]
  simp [unitors_inv_equal]

/-- The morphism from `B` to `G 𝟙` commutes with the actions. -/
@[reassoc]
theorem mul_unitHom : MonObj.mul ≫ unitHom G = unitHom G ▷ B ≫ (G.obj (𝟙_ E)).obj.a := by
  rw [unitHom, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, (G.obj (𝟙_ E)).act_mul]
  simp

end Comparison

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [IsCommMonObj B]

/-- The composite of a functor `G` with the forgetful functor from local modules over `B` is lax
monoidal, `G (X ⊗ Y)` is the tensor product over `B` of `G X` and `G Y`, and `G 𝟙` is `B`. In order:
the tensor comparison does not see on which factor `B` acts, on `G (X ⊗ Y)` the algebra acts through the
second factor, and the morphisms `G X ⊗_B G Y ⟶ G (X ⊗ Y)` and `B ⟶ G 𝟙` are isomorphisms. -/
def IsLaxLift (G : E ⥤ LocalModules B) [(G ⋙ LocalModules.forget B).LaxMonoidal] : Prop :=
  ∃ balanced : ∀ X Y : E, (G.obj X).obj.a ▷ (G.obj Y).obj.A ≫ compTensor G X Y =
      (α_ (G.obj X).obj.A B (G.obj Y).obj.A).hom ≫
        (G.obj X).obj.A ◁ ((β_ B (G.obj Y).obj.A).hom ≫ (G.obj Y).obj.a) ≫ compTensor G X Y,
    (∀ X Y : E, compTensor G X Y ▷ B ≫ (G.obj (X ⊗ Y)).obj.a =
      (α_ (G.obj X).obj.A (G.obj Y).obj.A B).hom ≫ (G.obj X).obj.A ◁ (G.obj Y).obj.a ≫ compTensor G X Y) ∧
    (∀ X Y : E, IsIso (tensorDesc (compTensor G X Y) (balanced X Y))) ∧ IsIso (unitHom G)

namespace IsLaxLift

variable {G : E ⥤ LocalModules B} [(G ⋙ LocalModules.forget B).LaxMonoidal]

theorem mk (balanced : ∀ X Y : E, (G.obj X).obj.a ▷ (G.obj Y).obj.A ≫ compTensor G X Y =
      (α_ (G.obj X).obj.A B (G.obj Y).obj.A).hom ≫
        (G.obj X).obj.A ◁ ((β_ B (G.obj Y).obj.A).hom ≫ (G.obj Y).obj.a) ≫ compTensor G X Y)
    (act_comparison : ∀ X Y : E, compTensor G X Y ▷ B ≫ (G.obj (X ⊗ Y)).obj.a =
      (α_ (G.obj X).obj.A (G.obj Y).obj.A B).hom ≫ (G.obj X).obj.A ◁ (G.obj Y).obj.a ≫ compTensor G X Y)
    (isIso : ∀ X Y : E, IsIso (tensorDesc (compTensor G X Y) (balanced X Y)))
    (isIso_unit : IsIso (unitHom G)) : IsLaxLift G :=
  Exists.intro balanced ⟨act_comparison, isIso, isIso_unit⟩

/-- The tensor comparison does not see on which factor `B` acts. -/
theorem balanced (h : IsLaxLift G) (X Y : E) : (G.obj X).obj.a ▷ (G.obj Y).obj.A ≫ compTensor G X Y =
    (α_ (G.obj X).obj.A B (G.obj Y).obj.A).hom ≫
      (G.obj X).obj.A ◁ ((β_ B (G.obj Y).obj.A).hom ≫ (G.obj Y).obj.a) ≫ compTensor G X Y :=
  h.1 X Y

/-- On the tensor product `B` acts through the second factor. -/
theorem act_comparison (h : IsLaxLift G) (X Y : E) :
    compTensor G X Y ▷ B ≫ (G.obj (X ⊗ Y)).obj.a =
      (α_ (G.obj X).obj.A (G.obj Y).obj.A B).hom ≫ (G.obj X).obj.A ◁ (G.obj Y).obj.a ≫ compTensor G X Y :=
  h.2.1 X Y

/-- The morphism `G X ⊗_B G Y ⟶ G (X ⊗ Y)` of the underlying objects induced by the lax monoidal
structure. -/
noncomputable def tensorHom (h : IsLaxLift G) (X Y : E) :
    (G.obj X ⊗ G.obj Y).obj.A ⟶ (G.obj (X ⊗ Y)).obj.A :=
  tensorDesc (compTensor G X Y) (h.balanced X Y)

/-- The induced morphism restricts to the comparison of the lax monoidal structure. -/
@[reassoc]
theorem tensorπ_tensorHom (h : IsLaxLift G) (X Y : E) :
    LocalModules.tensorπ (G.obj X) (G.obj Y) ≫ h.tensorHom X Y = compTensor G X Y :=
  tensorπ_desc _ (h.balanced X Y)

/-- The induced morphism is a morphism of modules. -/
theorem act_tensorHom (h : IsLaxLift G) (X Y : E) :
    (G.obj X ⊗ G.obj Y).obj.a ≫ h.tensorHom X Y =
      h.tensorHom X Y ▷ B ≫ (G.obj (X ⊗ Y)).obj.a := by
  rw [← cancel_epi (LocalModules.tensorπ (G.obj X) (G.obj Y) ▷ B), LocalModules.tensorπ_act_assoc,
    h.tensorπ_tensorHom, ← comp_whiskerRight_assoc, h.tensorπ_tensorHom, h.act_comparison]

/-- The comparison isomorphism `G X ⊗_B G Y ≅ G (X ⊗ Y)` of local modules. -/
noncomputable def tensorIso (h : IsLaxLift G) (X Y : E) : G.obj X ⊗ G.obj Y ≅ G.obj (X ⊗ Y) :=
  LocalModules.isoMk (@asIso _ _ _ _ (h.tensorHom X Y) (h.2.2.1 X Y)) (h.act_tensorHom X Y)

/-- The comparison isomorphism `B ≅ G 𝟙` of local modules. -/
noncomputable def unitIso (h : IsLaxLift G) : 𝟙_ (LocalModules B) ≅ G.obj (𝟙_ E) :=
  LocalModules.isoMk (@asIso _ _ _ _ (unitHom G) h.2.2.2) (mul_unitHom G)

/-- The comparison isomorphism restricts to the comparison of the lax monoidal structure. -/
@[reassoc]
theorem tensorπ_tensorIso (h : IsLaxLift G) (X Y : E) :
    LocalModules.tensorπ (G.obj X) (G.obj Y) ≫ (h.tensorIso X Y).hom.hom.f = compTensor G X Y :=
  h.tensorπ_tensorHom X Y

/-- Under the unit comparison the tensor comparison gives the left action of `B`. -/
theorem left_unit (h : IsLaxLift G) (X : E) :
    (β_ B (G.obj X).obj.A).hom ≫ (G.obj X).obj.a =
      unitHom G ▷ (G.obj X).obj.A ≫ compTensor G (𝟙_ E) X ≫ (G.map (λ_ X).hom).hom.f := by
  rw [unitHom]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% (h.balanced (𝟙_ E) X), associator_naturality_left_assoc,
    ← whisker_exchange_assoc, compTensor_left_unitality, leftUnitor_naturality]
  simp

/-- Under the unit comparison the tensor comparison gives the right action of `B`. -/
theorem right_unit (h : IsLaxLift G) (X : E) :
    (G.obj X).obj.a =
      (G.obj X).obj.A ◁ unitHom G ≫ compTensor G X (𝟙_ E) ≫ (G.map (ρ_ X).hom).hom.f := by
  have h1 : (G.obj X).obj.A ◁ (G.obj (𝟙_ E)).obj.a ≫ compTensor G X (𝟙_ E) =
      (α_ (G.obj X).obj.A (G.obj (𝟙_ E)).obj.A B).inv ≫ compTensor G X (𝟙_ E) ▷ B ≫
        (G.obj (X ⊗ 𝟙_ E)).obj.a := by
    rw [h.act_comparison, Iso.inv_hom_id_assoc]
  rw [unitHom]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h1, hom_comm (G.map (ρ_ X).hom), associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
    compTensor_right_unitality]
  simp

/-- The monoidal structure on the functor `G`. -/
noncomputable def coreMonoidal (h : IsLaxLift G) : G.CoreMonoidal where
  εIso := h.unitIso
  μIso := h.tensorIso
  μIso_hom_natural_left {X X'} f Y := by
    apply LocalModules.hom_ext
    rw [← cancel_epi (LocalModules.tensorπ (G.obj X) (G.obj Y)), LocalModules.comp_val, LocalModules.comp_val,
      LocalModules.tensorπ_whiskerRight_assoc, h.tensorπ_tensorIso, h.tensorπ_tensorIso_assoc,
      compTensor_natural_left]
  μIso_hom_natural_right {Y Y'} X f := by
    apply LocalModules.hom_ext
    rw [← cancel_epi (LocalModules.tensorπ (G.obj X) (G.obj Y)), LocalModules.comp_val, LocalModules.comp_val,
      LocalModules.tensorπ_whiskerLeft_assoc, h.tensorπ_tensorIso, h.tensorπ_tensorIso_assoc,
      compTensor_natural_right]
  associativity X Y Z := by
    apply LocalModules.hom_ext
    rw [← cancel_epi (LocalModules.tensorπ (G.obj X ⊗ G.obj Y) (G.obj Z)),
      ← cancel_epi (LocalModules.tensorπ (G.obj X) (G.obj Y) ▷ (G.obj Z).obj.A)]
    simp only [LocalModules.comp_val]
    rw [LocalModules.tensorπ_whiskerRight_assoc, h.tensorπ_tensorIso_assoc,
      ← comp_whiskerRight_assoc, h.tensorπ_tensorIso, compTensor_associativity,
      LocalModules.tensorπ_associator_assoc, LocalModules.tensorπ_whiskerLeft_assoc, h.tensorπ_tensorIso,
      ← whiskerLeft_comp_assoc, h.tensorπ_tensorIso]
  left_unitality X := by
    apply LocalModules.hom_ext
    rw [← cancel_epi (LocalModules.tensorπ (𝟙_ (LocalModules B)) (G.obj X)), LocalModules.tensorπ_leftUnitor]
    simp only [LocalModules.comp_val]
    rw [LocalModules.tensorπ_whiskerRight_assoc, h.tensorπ_tensorIso_assoc]
    exact h.left_unit X
  right_unitality X := by
    apply LocalModules.hom_ext
    rw [← cancel_epi (LocalModules.tensorπ (G.obj X) (𝟙_ (LocalModules B))), LocalModules.tensorπ_rightUnitor]
    simp only [LocalModules.comp_val]
    rw [LocalModules.tensorπ_whiskerLeft_assoc, h.tensorπ_tensorIso_assoc]
    exact h.right_unit X

/-- If the tensor comparisons are compatible with the braidings, then the monoidal structure is
braided. -/
noncomputable abbrev braided [BraidedCategory E] (h : IsLaxLift G)
    (hβ : ∀ X Y : E, compTensor G X Y ≫ (G.map (β_ X Y).hom).hom.f =
      (β_ (G.obj X).obj.A (G.obj Y).obj.A).hom ≫ compTensor G Y X) : G.Braided :=
  letI := h.coreMonoidal.toMonoidal
  { braided X Y := by
      change (h.tensorIso X Y).hom ≫ G.map (β_ X Y).hom =
        (β_ (G.obj X) (G.obj Y)).hom ≫ (h.tensorIso Y X).hom
      apply LocalModules.hom_ext
      rw [← cancel_epi (LocalModules.tensorπ (G.obj X) (G.obj Y)), LocalModules.comp_val,
        LocalModules.comp_val, h.tensorπ_tensorIso_assoc, hβ]
      exact ((congrArg (· ≫ (h.tensorIso Y X).hom.hom.f)
        (LocalModules.tensorπ_braiding (G.obj X) (G.obj Y))).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (h.tensorπ_tensorIso Y X)))).symm.trans (Category.assoc _ _ _) }

end IsLaxLift

end CatLib.LocalModules
