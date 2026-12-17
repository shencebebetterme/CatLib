/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:47:24 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FormalAssociatorDefect
public import CatLib.FusionCategory.Deformation.FunctorSeriesLifting

/-! # Formal associators and changes of tensorator

The tensor bifunctor on `C⟦t⟧` is fixed. We vary the associator through
natural isomorphisms satisfying the pentagon. This uses the same
unnormalized convention as `AssociatorDeformation`.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory FormalSeries
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- A formal associator `A(t)` satisfying the full pentagon, with `A(0) = α`. -/
structure FormalAssociator where
  /-- The deformed comparison on arbitrary objects of the formal category. -/
  iso : ∀ X Y Z : FormalSeries C, (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)
  /-- Its prescribed constant term. -/
  reduces : ∀ X Y Z, coeff (iso X Y Z).hom 0 = (α_ X.obj Y.obj Z.obj).hom
  /-- Naturality for arbitrary series of morphisms. -/
  natural : ∀ {X Y Z X' Y' Z' : FormalSeries C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (iso X' Y' Z').hom = (iso X Y Z).hom ≫ (f ⊗ₘ (g ⊗ₘ h))
  /-- The two paths around the pentagon agree as power series. -/
  pentagon : ∀ W X Y Z, (iso W X Y).hom ▷ Z ≫ (iso W (X ⊗ Y) Z).hom ≫ W ◁ (iso X Y Z).hom =
    (iso (W ⊗ X) Y Z).hom ≫ (iso W X (Y ⊗ Z)).hom

namespace FormalAssociator

/-- The original associator, as a constant series. -/
def trivial : FormalAssociator C where
  iso X Y Z := α_ X Y Z
  reduces _ _ _ := rfl
  natural := associator_naturality
  pentagon := MonoidalCategory.pentagon

/-- The identity comparison in degree zero. -/
def unitGauge : TwoCochain (𝟭 C) := (Functor.curriedTensorPreIsoPost (𝟭 C)).hom

variable {C}

omit [Preadditive C] [MonoidalPreadditive C] in
@[simp] theorem unitGauge_atTensor (X Y : C) : (unitGauge C).atTensor X Y = 𝟙 (X ⊗ Y) := rfl

/-- The series of comparison morphisms with the specified coefficients. -/
def tensor (a : ℕ → TwoCochain (𝟭 C)) (X Y : FormalSeries C) : X ⊗ Y ⟶ X ⊗ Y :=
  ofCoeffs fun n => (a n).atTensor X.obj Y.obj

omit [MonoidalPreadditive C] in
@[simp] theorem coeff_tensorGauge (a : ℕ → TwoCochain (𝟭 C)) (X Y : FormalSeries C) (n : ℕ) :
    coeff (tensor a X Y) n = (a n).atTensor X.obj Y.obj := rfl

omit [MonoidalPreadditive C] in
/-- Naturality extends from coefficient morphisms to arbitrary power series. -/
theorem tensor_natural (a : ℕ → TwoCochain (𝟭 C)) {X Y X' Y' : FormalSeries C}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ tensor a X' Y' = tensor a X Y ≫ (f ⊗ₘ g) := by
  ext n
  rw [coeff_comp, coeff_comp, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [coeff_tensorGauge, coeff_tensor, Prod.fst_swap, Prod.snd_swap,
    Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun q _ => (a p.1).natural_tensor _ _

/-- A natural endomorphism of the full formal tensor bifunctor. -/
def gaugeSeries (a : ℕ → TwoCochain (𝟭 C)) : TwoCochain (𝟭 (FormalSeries C)) where
  app X := {
    app Y := tensor a X Y
    naturality := by
      intro Y Z g
      simpa only [id_tensorHom] using! tensor_natural a (𝟙 X) g }
  naturality := by
    intro X Y f
    apply NatTrans.ext
    funext Z
    simpa only [tensorHom_id] using! tensor_natural a f (𝟙 Z)

@[simp] theorem gaugeSeries_app (a : ℕ → TwoCochain (𝟭 C)) (X Y : FormalSeries C) :
    (gaugeSeries a).atTensor X Y = tensor a X Y := rfl

omit [MonoidalPreadditive C] in
/-- A gauge reducing to the identity is invertible to every order. -/
theorem isIso_tensor (a : ℕ → TwoCochain (𝟭 C)) (ha : a 0 = unitGauge C)
    (X Y : FormalSeries C) : IsIso (tensor a X Y) := by
  rw [isIso_iff_coeff_zero, coeff_tensorGauge, ha, unitGauge_atTensor]
  exact inferInstanceAs (IsIso (𝟙 (X.obj ⊗ Y.obj)))

/-- The tensorator `a(t)` with invertible components. -/
def gaugeIso (a : ℕ → TwoCochain (𝟭 C)) (ha : a 0 = unitGauge C)
    (X Y : FormalSeries C) : X ⊗ Y ≅ X ⊗ Y :=
  @asIso _ _ _ _ _ (isIso_tensor a ha X Y)

/-- The error `a_L ≫ A - α ≫ a_R` of the associator gauge square. -/
def defect (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C)) (X Y Z : FormalSeries C) :
    (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z) :=
  AssociatorDefect.error (fun U V T => (x.iso U V T).hom) (gaugeSeries a) X Y Z

private theorem constant_tensor {X Y U V : FormalSeries C} (f : X.obj ⟶ Y.obj)
    (g : U.obj ⟶ V.obj) : (constant (X := X) (Y := Y) f ⊗ₘ constant (X := U) (Y := V) g) =
      constant (f ⊗ₘ g) := by
  rw [tensor_def, constant_whiskerRight, whiskerLeft_constant, constant_comp_constant, tensorHom_def]

/-- Naturality of the coefficient of the defect. -/
theorem natural_coeff (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C)) (n : ℕ)
    {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ coeff (x.defect a ⟨X'⟩ ⟨Y'⟩ ⟨Z'⟩) n =
      coeff (x.defect a ⟨X⟩ ⟨Y⟩ ⟨Z⟩) n ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  have he := AssociatorDefect.natural (fun U V T => (x.iso U V T).hom) (gaugeSeries a)
    ((inclusion C).map f) ((inclusion C).map g) ((inclusion C).map h) (x.natural _ _ _)
  simpa only [inclusion_map, constant_tensor, coeff_constant_comp, coeff_comp_constant]
    using! congrArg (fun t => coeff t n) he

/-- The degree-`n` mismatch as a natural three-cochain. -/
def obstruction (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C)) (n : ℕ) :
    AssociatorCochain C where
  app X := {
    app Y := {
      app Z := coeff (x.defect a ⟨X⟩ ⟨Y⟩ ⟨Z⟩) n
      naturality := by
        intro Z Z' h
        simpa using x.natural_coeff a n (𝟙 X) (𝟙 Y) h }
    naturality := by
      intro Y Y' g
      ext Z
      simpa using x.natural_coeff a n (𝟙 X) g (𝟙 Z) }
  naturality := by
    intro X X' f
    ext Y Z
    simpa using x.natural_coeff a n f (𝟙 Y) (𝟙 Z)

@[simp] theorem obstruction_app (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C))
    (n : ℕ) (X Y Z : C) :
    (x.obstruction a n).atTriple X Y Z = coeff (x.defect a ⟨X⟩ ⟨Y⟩ ⟨Z⟩) n := rfl

theorem obstruction_zero (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C))
    (ha : a 0 = unitGauge C) : x.obstruction a 0 = 0 := by
  ext X Y Z
  change (x.obstruction a 0).atTriple X Y Z = 0
  simp [defect, AssociatorDefect.error, TwoCochain.leftTree, TwoCochain.rightTree, x.reduces,
    ha, const]

end FormalAssociator
end CatLib.DavydovYetter
