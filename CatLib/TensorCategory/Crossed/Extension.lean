/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:09:05 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Neutral
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso

/-! # Crossing arbitrary objects past an equivariant object

For `Y : EquivariantObject G C` the crossings on simple objects of `C`
extend uniquely to a natural isomorphism `(- ⊗ Y.obj) ≅ (Y.obj ⊗ -)`.
On every homogeneous component this extension uses the given crossed braiding.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
namespace CatLib.CrossedBraiding
open CategoricalGroupAction
open scoped Classical

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]
  {γ : FusionGrading k C G} (B : CrossedBraiding γ)


/-- Extend the simple crossings with `Y` by linearity. -/
def exchangeNat (Y : EquivariantObject G C) :
    tensorRight Y.obj ≅ tensorLeft Y.obj :=
  Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) _ _
    (fun i => B.withIso ((γ.component_simple_rep _ i).mpr rfl) (Y.u (γ.degree i)))

/-- The crossing `X ⊗ Y.obj ≅ Y.obj ⊗ X`, with only `Y` equivariant. -/
def exchange (X : C) (Y : EquivariantObject G C) : X ⊗ Y.obj ≅ Y.obj ⊗ X :=
  (B.exchangeNat Y).app X

variable {X X' : C} {Y Y' : EquivariantObject G C}

@[reassoc] theorem exchange_left (f : X ⟶ X') (Y : EquivariantObject G C) :
    f ▷ Y.obj ≫ (B.exchange X' Y).hom = (B.exchange X Y).hom ≫ Y.obj ◁ f :=
  (B.exchangeNat Y).hom.naturality f

theorem exchange_rep (i : SimpleClass C) (Y : EquivariantObject G C) :
    (B.exchange i.rep Y).hom =
      (B.withIso ((γ.component_simple_rep _ i).mpr rfl) (Y.u (γ.degree i))).hom :=
  Semisimple.isoOfSimpleComponents_hom_app k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) (tensorRight Y.obj) (tensorLeft Y.obj)
    (fun i => B.withIso ((γ.component_simple_rep _ i).mpr rfl) (Y.u (γ.degree i))) i

/-- On objects in degree `g` the crossing is explicitly `c X Y ≫ (Y.u g).hom ▷ X`. -/
theorem exchange_homogeneous {g : G} (hx : γ.component k C g X) (Y : EquivariantObject G C) :
    (B.exchange X Y).hom = (B.withIso hx (Y.u g)).hom := by
  apply Semisimple.map_ext_simple (tensorRight Y.obj) (IsMultifusionCategory.semisimple (k := k) X)
  intro i f
  by_cases hf : f = 0
  · simp [hf]
  have e := hx i ⟨f,hf⟩
  subst g
  change f ▷ Y.obj ≫ _ = f ▷ Y.obj ≫ _
  rw [B.exchange_left, B.exchange_rep, B.withIso_left ((γ.component_simple_rep _ i).mpr rfl) hx]

/-- On degree `1` the exchange forgets the equivariant structure on `Y`. -/
theorem exchange_neutral (hx : γ.component k C 1 X) (Y : EquivariantObject G C) :
    (B.exchange X Y).hom = (B.neutralIso hx Y.obj).hom := by
  rw [B.exchange_homogeneous hx, withIso_hom, Y.u_one]
  exact (B.withIso_hom hx ((oneIso G C).app _)).symm

@[reassoc] theorem exchange_right (X : C) (f : Y ⟶ Y') :
    X ◁ f.hom ≫ (B.exchange X Y').hom = (B.exchange X Y).hom ≫ f.hom ▷ X := by
  apply Semisimple.map_ext_simple (tensorRight Y.obj) (IsMultifusionCategory.semisimple (k := k) X)
  intro i a
  change a ▷ Y.obj ≫ _ = a ▷ Y.obj ≫ _
  rw [← whisker_exchange_assoc, B.exchange_left, B.exchange_left_assoc, B.exchange_rep,
    B.exchange_rep, B.withIso_right_assoc _ _ _ f.hom (f.comm _), whisker_exchange]

set_option backward.isDefEq.respectTransparency false in
/-- The crossing respects tensor products of equivariant objects. -/
theorem exchange_forward (X : C) (Y Z : EquivariantObject G C) :
    (α_ X Y.obj Z.obj).hom ≫ (B.exchange X (Y ⊗ Z)).hom ≫ (α_ Y.obj Z.obj X).hom =
      (B.exchange X Y).hom ▷ Z.obj ≫ (α_ Y.obj X Z.obj).hom ≫ Y.obj ◁ (B.exchange X Z).hom := by
  apply Semisimple.map_ext_simple (tensorRight Y.obj ⋙ tensorRight Z.obj)
    (IsMultifusionCategory.semisimple (k := k) X)
  intro i f
  change f ▷ Y.obj ▷ Z.obj ≫ _ = f ▷ Y.obj ▷ Z.obj ≫ _
  have loc : (α_ i.rep Y.obj Z.obj).hom ≫ (B.exchange i.rep (Y ⊗ Z)).hom ≫
      (α_ Y.obj Z.obj i.rep).hom = (B.exchange i.rep Y).hom ▷ Z.obj ≫
        (α_ Y.obj i.rep Z.obj).hom ≫ Y.obj ◁ (B.exchange i.rep Z).hom := by
    rw [B.exchange_rep, B.exchange_rep, B.exchange_rep]
    exact B.withIso_forward _ (Y.u _) (Z.u _) ((Y ⊗ Z).u _) rfl
  rw [associator_naturality_left_assoc]
  change _ ≫ f ▷ (Y ⊗ Z).obj ≫ _ = _
  erw [B.exchange_left_assoc f (Y ⊗ Z)]
  change _ ≫ _ ≫ (Y.obj ⊗ Z.obj) ◁ f ≫ _ = _
  erw [associator_naturality_right, ← Category.assoc (B.exchange i.rep (Y ⊗ Z)).hom,
    ← Category.assoc, loc]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, B.exchange_left, comp_whiskerRight, Category.assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp Y.obj (f ▷ Z.obj), B.exchange_left, whiskerLeft_comp]

/-- Crossing a tensor product past `Z` is the ordinary reverse hexagon,
even when neither tensor factor has an equivariant structure. -/
theorem exchange_reverse (X Y : C) (Z : EquivariantObject G C) :
    (α_ X Y Z.obj).inv ≫ (B.exchange (X ⊗ Y) Z).hom ≫ (α_ Z.obj X Y).inv =
    X ◁ (B.exchange Y Z).hom ≫ (α_ X Z.obj Y).inv ≫ (B.exchange X Z).hom ▷ Y := by
  apply Semisimple.map_ext_simple (tensorRight (Y ⊗ Z.obj))
    (IsMultifusionCategory.semisimple (k := k) X)
  intro i f
  apply Semisimple.map_ext_simple (tensorRight Z.obj ⋙ tensorLeft i.rep)
    (IsMultifusionCategory.semisimple (k := k) Y)
  intro j g
  have loc : (α_ i.rep j.rep Z.obj).inv ≫ (B.exchange (i.rep ⊗ j.rep) Z).hom ≫
      (α_ Z.obj i.rep j.rep).inv = i.rep ◁ (B.exchange j.rep Z).hom ≫
        (α_ i.rep Z.obj j.rep).inv ≫ (B.exchange i.rep Z).hom ▷ j.rep := by
    have hi := (γ.component_simple_rep _ i).mpr rfl
    have hj := (γ.component_simple_rep _ j).mpr rfl
    rw [B.exchange_homogeneous (γ.tensor_support hi hj), B.exchange_homogeneous hi,
      B.exchange_homogeneous hj]
    exact B.withIso_reverse hi hj _ _ _ (Z.mul _ _)
  have h₁ := associator_inv_naturality f g (𝟙 Z.obj)
  have h₂ := associator_inv_naturality f (𝟙 Z.obj) g
  have h₃ := associator_inv_naturality (𝟙 Z.obj) f g
  simp only [tensorHom_id, id_tensorHom] at h₁ h₂ h₃
  have h₄ : (f ⊗ₘ g ▷ Z.obj) ≫ X ◁ (B.exchange Y Z).hom =
      i.rep ◁ (B.exchange j.rep Z).hom ≫ (f ⊗ₘ Z.obj ◁ g) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, B.exchange_left]
  have h₅ : (f ▷ Z.obj ⊗ₘ g) ≫ (B.exchange X Z).hom ▷ Y =
      (B.exchange i.rep Z).hom ▷ j.rep ≫ (Z.obj ◁ f ⊗ₘ g) := by
    rw [← tensorHom_id (B.exchange X Z).hom, ← tensorHom_id (B.exchange i.rep Z).hom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, B.exchange_left]
  change i.rep ◁ g ▷ Z.obj ≫ f ▷ (Y ⊗ Z.obj) ≫ _ =
      i.rep ◁ g ▷ Z.obj ≫ f ▷ (Y ⊗ Z.obj) ≫ _
  rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc]
  rw [← Category.assoc, h₁, Category.assoc, B.exchange_left_assoc, h₃,
    ← Category.assoc (B.exchange (i.rep ⊗ j.rep) Z).hom, ← Category.assoc, loc]
  rw [← Category.assoc (f ⊗ₘ g ▷ Z.obj), h₄, Category.assoc _ (f ⊗ₘ Z.obj ◁ g),
    ← Category.assoc (f ⊗ₘ Z.obj ◁ g),
    h₂, Category.assoc _ (f ▷ Z.obj ⊗ₘ g), h₅]
  simp only [Category.assoc]

/-- Compatibility of the extended exchange with translation of the first object. -/
theorem exchange_translate (X : C) (Y : EquivariantObject G C) (h : G) :
    μ (act C h) X Y.obj ≫ (act C h).map (B.exchange X Y).hom ≫
        δ (act C h) Y.obj X ≫ (Y.u h).hom ▷ (act C h).obj X =
      (act C h).obj X ◁ (Y.u h).hom ≫ (B.exchange ((act C h).obj X) Y).hom := by
  let F := act C h
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  apply Semisimple.map_ext_simple (F ⋙ tensorRight (F.obj Y.obj))
    (IsMultifusionCategory.semisimple (k := k) X)
  intro i f
  change F.map f ▷ F.obj Y.obj ≫ _ = F.map f ▷ F.obj Y.obj ≫ _
  have μf := μ_natural F f (𝟙 Y.obj)
  have δf := δ_natural F (𝟙 Y.obj) f
  simp only [F.map_id, tensorHom_id, id_tensorHom] at μf δf
  have loc : μ F i.rep Y.obj ≫ F.map (B.exchange i.rep Y).hom ≫
      δ F Y.obj i.rep ≫ (Y.u h).hom ▷ F.obj i.rep =
    F.obj i.rep ◁ (Y.u h).hom ≫ (B.exchange (F.obj i.rep) Y).hom := by
    have hi := (γ.component_simple_rep _ i).mpr rfl
    rw [B.exchange_homogeneous hi, B.exchange_homogeneous (B.translate h hi)]
    exact B.withIso_translate hi Y h
  rw [← Category.assoc, μf, Category.assoc, ← F.map_comp_assoc, B.exchange_left, F.map_comp,
    Category.assoc, ← Category.assoc (F.map (Y.obj ◁ f)), ← δf, Category.assoc, whisker_exchange,
    ← Category.assoc (δ F Y.obj i.rep), ← Category.assoc (F.map (B.exchange i.rep Y).hom),
    ← Category.assoc, loc, Category.assoc, ← B.exchange_left, ← whisker_exchange_assoc]

end CatLib.CrossedBraiding
