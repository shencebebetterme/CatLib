/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Classification.WeakEquivalence
public import CatLib.TensorCategory.SimpleUnit.Laws
public import Mathlib.CategoryTheory.Preadditive.Schur

@[expose] public section
open CatLib
/-! # Units as condensates through another object -/

universe w u

open CategoryTheory CategoryTheory.Limits Bicategory CatLib.TensorCategory CatLib.TwoCategory

namespace CatLib.TwoCategory.FusionTwo

variable {k : Type w} [Field k]

open MonoidalCategory in
/-- A nonzero morphism out of the unit of a fusion category is a split monomorphism. -/
theorem exists_retraction_of_unit {C : Type*} [Category C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [AdmitsFusion k C] {Y : C} (η : 𝟙_ C ⟶ Y) (hη : η ≠ 0) :
    ∃ r : Y ⟶ 𝟙_ C, η ≫ r = 𝟙 _ := by
  obtain ⟨a, ha⟩ := (inferInstance : AdmitsFusion k C).abelian
  subst ha
  have := AdmitsTensor.simple_unit k C
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := (AdmitsMultifusion.toHasSimpleBiproducts k).decompose Y
  obtain ⟨j, hj⟩ : ∃ j, η ≫ e.hom ≫ b.π j ≠ 0 := by
    by_contra! h
    refine hη ?_
    have h0 : η ≫ e.hom = 0 := by
      rw [← Category.comp_id (η ≫ e.hom), ← IsBilimit.total hb, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [← Category.assoc, Category.assoc η, h, zero_comp]
    rw [← Category.comp_id η, ← e.hom_inv_id, reassoc_of% h0, zero_comp]
  have := hS j
  have := isIso_of_hom_simple hj
  exact ⟨e.hom ≫ b.π j ≫ inv (η ≫ e.hom ≫ b.π j), by
    simpa only [Category.assoc] using IsIso.hom_inv_id (η ≫ e.hom ≫ b.π j)⟩

/-- Whiskering the unit of an adjunction on the side of the left adjoint is a split
monomorphism. -/
theorem eq_zero_of_comp_unit {B : LinearTwoCat.{w, u} k} {y z : B} {f : y ⟶ z} {g : z ⟶ y}
    (A : Bicategory.Adjunction f g) {e : y ⟶ y} (ι : e ⟶ 𝟙 y) (h : ι ≫ A.unit = 0) :
    ι ▷ f = 0 := by
  have ht := A.left_triangle
  simp only [Bicategory.leftZigzag, bicategoricalComp] at ht
  have h0 : ι ▷ f ≫ A.unit ▷ f = 0 := by
    rw [← Bicategory.comp_whiskerRight, h]
    simpa using CatLib.TwoCategory.LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : e ⟶ f ≫ g) f
  have h1 : ι ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv = 0 := by
    rw [← ht, reassoc_of% h0, zero_comp]
  exact (cancel_mono ((λ_ f).hom ≫ (ρ_ f).inv)).1 (h1.trans zero_comp.symm)

/-- A dualisable 1-morphism with nonzero identity makes the unit of its source a condensate of one
composite through its target. -/
theorem isCondensate_unit_dual {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι}
    [AdmitsFusion k (D.EndUnit i)]
    (hadj : ∀ {x y : D.hom i i} (f : x ⟶ y), HasBothAdjoints f) {x : D.hom i j} (hx : ¬ IsZero (𝟙 x))
    {y : D.hom j i} (hxy : D.IsDualPair x y) :
    (D.hom i i).IsCondensate (fun _ : PUnit.{1} => D.tensor x y) (D.unit i) := by
  obtain ⟨ev, coev, ⟨z⟩, -⟩ := hxy
  obtain ⟨⟨g, A⟩⟩ := (hadj coev).1.nonempty
  have hcoev : ¬ IsZero coev := fun hc => by
    have := ((D.right x).linear (D.unit i) (D.tensor x y)).1
    exact hx (IsZero.of_iso (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerLeft _
      (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerRight _ (CategoryTheory.Functor.map_isZero _ hc))) z.symm)
  have hη : A.unit ≠ 0 := fun h0 => hcoev ((IsZero.iff_id_eq_zero _).2 (by
    have h1 := eq_zero_of_comp_unit A (𝟙 (𝟙 (D.unit i))) (by rw [Category.id_comp, h0])
    rw [Bicategory.id_whiskerRight] at h1
    calc 𝟙 coev = (λ_ coev).inv ≫ 𝟙 _ ≫ (λ_ coev).hom := by simp
      _ = 0 := by rw [h1, zero_comp, comp_zero]))
  obtain ⟨r, hr⟩ := exists_retraction_of_unit (k := k) (C := D.EndUnit i) A.unit hη
  exact ⟨1, fun _ => PUnit.unit, fun _ => coev, fun _ => g, fun _ => A.unit, fun _ => r,
    (Fin.sum_univ_one _).trans hr⟩

end CatLib.TwoCategory.FusionTwo
