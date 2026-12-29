/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:10:22 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.DisconnectedBlocks
public import CatLib.TensorCategory.TensorExact

/-! # Indecomposability detected by monoidal product splittings

The two-sided ideal criterion agrees with the formulation by arbitrary
monoidal product decompositions used for the center classification.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory BlockMorita
open scoped CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u v
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C]

/-- It suffices to rule out nontrivial monoidal product decompositions
in the same universes as the given category. -/
theorem IsIndecomposableMultitensorCategory.of_products [MultifusionCategory k C]
    (h : ∀ (A B : Type u) [Category.{v} A] [Category.{v} B] [MonoidalCategory A]
      [MonoidalCategory B] (F : C ⥤ A × B) [F.Monoidal], F.IsEquivalence →
        (∀ X : A, IsZero X) ∨ (∀ X : B, IsZero X)) :
    IsIndecomposableMultitensorCategory C := by
  intro S T hs ht disj split
  obtain ⟨U,V,su,tv,⟨b⟩⟩ := split (𝟙_ C)
  let u := leftUnitRetract b
  let v := rightUnitRetract b
  let := diagonalMonoidal k u
  let := diagonalMonoidal k v
  obtain ⟨e,_,⟨_⟩⟩ := exists_product_equivalence k hs ht disj split b su tv
  let := e.inverseMonoidal
  rcases h _ _ e.inverse e.isEquivalence_inverse with a|a
  · left
    rw [left_ideal_eq_block k hs ht disj b su tv]
    exact fun X x => (block u u).ι.map_isZero (a ⟨X,x⟩)
  · right
    rw [right_ideal_eq_block k hs ht disj b su tv]
    exact fun X x => (block v v).ι.map_isZero (a ⟨X,x⟩)


section
variable [FiniteMultitensorCategory k C]
open scoped ZeroObject CategoryTheory.Prod

/-- In an indecomposable category two nonzero objects can be linked by
a tensor factor. This uses the two-sided ideal of objects that annihilate
all left translates of the second object. -/
theorem IsIndecomposableMultitensorCategory.exists_middle_factor
    (h : IsIndecomposableMultitensorCategory C) {X Y : C} (x : ¬ IsZero X) (y : ¬ IsZero Y) :
    ∃ Z : C, ¬ IsZero (X ⊗ (Z ⊗ Y)) := by
  let I : ObjectProperty C := fun U => ∀ Z, IsZero (U ⊗ (Z ⊗ Y))
  have hi : IsSerreTensorIdeal I := {
    exists_zero := ⟨0, isZero_zero C, fun Z => (tensorRight _).map_isZero (isZero_zero C)⟩
    prop_of_mono f _ t Z := IsZero.of_mono ((tensorRight (Z ⊗ Y)).map f) (t Z)
    prop_of_epi f _ t Z := IsZero.of_epi ((tensorRight (Z ⊗ Y)).map f) (t Z)
    prop_X₂_of_shortExact ex t u Z :=
      (ObjectProperty.inverseImage (IsZero (C := C)) (tensorRight (Z ⊗ Y))).prop_X₂_of_shortExact
        ex (t Z) (u Z)
    tensor_left A U t Z := ((tensorLeft A).map_isZero (t Z)).of_iso (α_ _ _ _)
    tensor_right U A t Z := (t (A ⊗ Z)).of_iso
      ((α_ _ _ _) ≪≫ (tensorLeft U).mapIso (α_ A Z Y).symm) }
  rcases hi.zero_or_all k h with w|w
  · exact not_forall.mp (fun t => x (w X t))
  · exact (y ((w (𝟙_ C) (𝟙_ C)).of_iso ((λ_ _) ≪≫ (λ_ Y)).symm)).elim

private theorem zero_factors {A B : Type*} [Category* A] [Category* B]
    {X : A} {Y : B} (h : IsZero (X,Y)) : IsZero X ∧ IsZero Y := by
  constructor
  · refine ⟨fun Z => ⟨⟨⟨(h.to_ (Z,Y)).1⟩, fun f => ?_⟩⟩,
      fun Z => ⟨⟨⟨(h.from_ (Z,Y)).1⟩, fun f => ?_⟩⟩⟩
    · exact congrArg (fun t => t.1) (h.eq_of_src (f ×ₘ 𝟙 Y) (h.to_ (Z,Y)))
    · exact congrArg (fun t => t.1) (h.eq_of_tgt (f ×ₘ 𝟙 Y) (h.from_ (Z,Y)))
  · refine ⟨fun Z => ⟨⟨⟨(h.to_ (X,Z)).2⟩, fun f => ?_⟩⟩,
      fun Z => ⟨⟨⟨(h.from_ (X,Z)).2⟩, fun f => ?_⟩⟩⟩
    · exact congrArg (fun t => t.2) (h.eq_of_src (𝟙 X ×ₘ f) (h.to_ (X,Z)))
    · exact congrArg (fun t => t.2) (h.eq_of_tgt (𝟙 X ×ₘ f) (h.from_ (X,Z)))

open Functor.Monoidal in
/-- Any monoidal product decomposition of an indecomposable category
has a zero factor. The targets need no linear or additive structure. -/
theorem IsIndecomposableMultitensorCategory.products
    (hc : IsIndecomposableMultitensorCategory C)
    {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (F : C ⥤ A × B) [F.Monoidal] [F.IsEquivalence] :
    (∀ X : A, IsZero X) ∨ (∀ Y : B, IsZero Y) := by
  by_contra! h
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  let O := F.obj 0
  let e := F.asEquivalence
  let X := e.inverse.obj (a,O.2)
  let Y := e.inverse.obj (O.1,b)
  have x : ¬ IsZero X := fun h => ha (zero_factors
    (IsZero.of_full_of_faithful_of_isZero e.inverse (a,O.2) h)).1
  have y : ¬ IsZero Y := fun h => hb (zero_factors
    (IsZero.of_full_of_faithful_of_isZero e.inverse (O.1,b) h)).2
  obtain ⟨Z,hz⟩ := hc.exists_middle_factor k x y
  let L := CategoryTheory.Prod.fst A B
  let R := CategoryTheory.Prod.snd A B
  let i : L.obj (F.obj Y) ≅ L.obj O := L.mapIso (Y := (O.1,b)) (e.counitIso.app (O.1,b))
  let j : R.obj (F.obj X) ≅ R.obj O := R.mapIso (Y := (a,O.2)) (e.counitIso.app (a,O.2))
  let l : L.obj (F.obj (X ⊗ (Z ⊗ Y))) ≅ L.obj O :=
    L.mapIso (F.mapIso (α_ X Z Y).symm ≪≫ (μIso F (X ⊗ Z) Y).symm) ≪≫
      (tensorLeft (F.obj (X ⊗ Z)).1).mapIso i ≪≫
      L.mapIso (μIso F (X ⊗ Z) 0 ≪≫ F.mapIso (((tensorLeft (X ⊗ Z)).map_isZero
        (isZero_zero C)).isoZero))
  let r : R.obj (F.obj (X ⊗ (Z ⊗ Y))) ≅ R.obj O :=
    R.mapIso (μIso F X (Z ⊗ Y)).symm ≪≫
      (tensorRight (F.obj (Z ⊗ Y)).2).mapIso j ≪≫
      R.mapIso (μIso F 0 (Z ⊗ Y) ≪≫ F.mapIso (((tensorRight (Z ⊗ Y)).map_isZero
        (isZero_zero C)).isoZero))
  exact hz ((isZero_zero C).of_iso (F.preimageIso (l.prod r)))

end

/-- For multifusion categories the ideal and product formulations of
indecomposability are equivalent. -/
theorem indecomposable_iff_products [MultifusionCategory k C] :
    IsIndecomposableMultitensorCategory C ↔
      ∀ (A B : Type u) [Category.{v} A] [Category.{v} B] [MonoidalCategory A]
        [MonoidalCategory B] (F : C ⥤ A × B) [F.Monoidal], F.IsEquivalence →
          (∀ X : A, IsZero X) ∨ (∀ X : B, IsZero X) :=
  ⟨fun h _ _ _ _ _ _ F _ _ => h.products k F,
    IsIndecomposableMultitensorCategory.of_products k⟩

end CatLib
