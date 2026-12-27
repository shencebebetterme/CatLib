/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A pseudofunctor that matches the endomorphisms of generators is a biequivalence.
-/
public import CatLib.CategoryTheory.Bicategory.Whitehead
public import CatLib.CategoryTheory.Bicategory.PointFamily.Basic
public import CatLib.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
public import CatLib.TensorCategory.Module.SeparableAlgebra
public import CatLib.TwoCategory.Reduction.MonadSplits

@[expose] public section
/-! # Biequivalences from generators -/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CatLib.TwoCategory.Reduction

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : M ⥤ᵖ D) {a : M}

/-- A separable monad on an image pulls back along a fully faithful functor on endomorphisms. -/
theorem exists_monad_preimage [(F.mapFunctor a a).Full] [(F.mapFunctor a a).Faithful]
    (p : a ⟶ a) [MonObj (F.map p)] (hp : CatLib.IsSeparableAlgebraObject (F.map p)) :
    ∃ _ : MonObj p, CatLib.IsSeparableAlgebraObject p ∧ mapMul F (monadMul p) = monadMul (F.map p) := by
  have surj : ∀ {f g : a ⟶ a} (x : F.map f ⟶ F.map g), ∃ y : f ⟶ g, F.map₂ y = x :=
    fun x => (F.mapFunctor a a).map_surjective x
  have inj : ∀ {f g : a ⟶ a} {x y : f ⟶ g}, F.map₂ x = F.map₂ y → x = y :=
    fun h => (F.mapFunctor a a).map_injective h
  obtain ⟨u, hu⟩ := surj ((F.mapId a).hom ≫ monadUnit (F.map p))
  obtain ⟨m, hm⟩ := surj ((F.mapComp p p).hom ≫ monadMul (F.map p))
  obtain ⟨c, ⟨hl, hr⟩, hc⟩ := hp
  obtain ⟨s, hs⟩ := surj (c ≫ (F.mapComp p p).inv)
  let _ : MonObj p :=
    { one := u
      mul := m
      one_mul := by
        change u ▷ p ≫ m = (λ_ p).hom
        refine inj ?_
        have h : monadUnit (F.map p) ▷ F.map p ≫ monadMul (F.map p) = _ := MonObj.one_mul (F.map p)
        simp [hu, hm, F.map₂_whisker_right, F.map₂_left_unitor]
        rw [h]
        rfl
      mul_one := by
        change p ◁ u ≫ m = (ρ_ p).hom
        refine inj ?_
        have h : F.map p ◁ monadUnit (F.map p) ≫ monadMul (F.map p) = _ :=
          MonObj.mul_one (F.map p)
        simp [hu, hm, F.map₂_whisker_left, F.map₂_right_unitor]
        rw [h]
        rfl
      mul_assoc := by
        change m ▷ p ≫ m = (α_ p p p).hom ≫ p ◁ m ≫ m
        refine inj ?_
        have h : monadMul (F.map p) ▷ F.map p ≫ monadMul (F.map p) = _ :=
          MonObj.mul_assoc (F.map p)
        simp [hm, F.map₂_whisker_right, F.map₂_whisker_left, F.map₂_associator]
        rw [h]
        rfl }
  refine ⟨inferInstance, ⟨s, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change m ≫ s = p ◁ s ≫ (α_ p p p).inv ≫ m ▷ p
    refine inj ?_
    simp [hs, hm, F.map₂_whisker_right, F.map₂_whisker_left, map₂_associator_inv',
      reassoc_of% (show monadMul (F.map p) ≫ c = _ from hl)]
  · change m ≫ s = s ▷ p ≫ (α_ p p p).hom ≫ p ◁ m
    refine inj ?_
    simp [hs, hm, F.map₂_whisker_right, F.map₂_whisker_left, F.map₂_associator,
      reassoc_of% (show monadMul (F.map p) ≫ c = _ from hr)]
  · change s ≫ m = 𝟙 p
    refine inj ?_
    simp [hs, hm, show c ≫ monadMul (F.map p) = 𝟙 _ from hc]
  · change (F.mapComp p p).inv ≫ F.map₂ m = _
    rw [hm, Iso.inv_hom_id_assoc]

variable {k : Type w} [Field k] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyFiniteLinear k D]

end CatLib.TwoCategory.Reduction
