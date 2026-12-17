/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:35:33 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Symmetric

/-! # Evaluation of oriented Brauer diagrams

A dual pair with the prescribed circle value interprets each generator
and respects every defining relation. Evaluation intertwines the tensor
product and the braiding on the nose.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
universe v
variable {k : Type v} [CommRing k] {t : k} {σ : Option k}
  {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (X Y : C) [ExactPairing X Y]

/-- Interpret the two orientations as the members of the chosen dual pair. -/
def interpret : Boundary → C
  | .up => X
  | .down => Y
  | .empty => 𝟙_ C
  | .tensor a b => interpret a ⊗ interpret b

variable (form : σ.isSome → (X ≅ Y))

/-- Interpret the generating morphisms, extended by linearity,
composition and juxtaposition. -/
def value {a b} : Term k σ a b → (interpret X Y a ⟶ interpret X Y b)
  | .ident _ => 𝟙 _
  | .comp f g => value f ≫ value g
  | .parallel f g => value f ⊗ₘ value g
  | .zero => 0
  | .add f g => value f + value g
  | .scale r f => r • value f
  | .assoc a b c => (α_ (interpret X Y a) (interpret X Y b) (interpret X Y c)).hom
  | .unassoc a b c => (α_ (interpret X Y a) (interpret X Y b) (interpret X Y c)).inv
  | .left a => (λ_ (interpret X Y a)).hom
  | .unleft a => (λ_ (interpret X Y a)).inv
  | .right a => (ρ_ (interpret X Y a)).hom
  | .unright a => (ρ_ (interpret X Y a)).inv
  | .cross a b => (β_ (interpret X Y a) (interpret X Y b)).hom
  | .cup => η_ X Y
  | .cap => ε_ X Y
  | .form h => (form h).hom
  | .unform h => (form h).inv

variable (dim : η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y = t • 𝟙 (𝟙_ C))

variable (signed : ∀ h : σ.isSome, (β_ X X).hom ≫ ((form h).hom ⊗ₘ 𝟙 X) ≫ ε_ X Y =
    σ.get h • (((form h).hom ⊗ₘ 𝟙 X) ≫ ε_ X Y))

include dim signed in
theorem value_eq {a b} {f g : Term k σ a b} (h : Rel t σ f g) : value X Y form f = value X Y form g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | comp _ _ ih jh => simp only [value,ih,jh]
  | parallel _ _ ih jh => simp only [value,ih,jh]
  | add _ _ ih jh => simp only [value,ih,jh]
  | scale r _ ih => simp only [value,ih]
  | circle => exact dim
  | signed h => exact signed h
  | form_inv h => exact (form h).hom_inv_id
  | inv_form h => exact (form h).inv_hom_id
  | snake_down => simp [value,interpret]
  | snake_up => simp [value,interpret]
  | hexagon => simp only [value,interpret,id_tensorHom,tensorHom_id,BraidedCategory.hexagon_forward]
  | hexagon_rev => simp only [value,interpret,id_tensorHom,tensorHom_id,BraidedCategory.hexagon_reverse]
  | cross_nat => simp only [value,BraidedCategory.braiding_naturality]
  | pentagon => simp only [value,interpret,id_tensorHom,tensorHom_id,MonoidalCategory.pentagon]
  | triangle => simp only [value,interpret,id_tensorHom,tensorHom_id,MonoidalCategory.triangle]
  | assoc_nat => simp only [value,MonoidalCategory.associator_naturality]
  | interchange => simp only [value,tensorHom_comp_tensorHom]
  | add_assoc => simp only [value,_root_.add_assoc]
  | add_comm => exact _root_.add_comm _ _
  | mul_smul => simp [value,mul_smul]
  | add_smul => exact _root_.add_smul _ _ _
  | smul_add => exact _root_.smul_add _ _ _
  | _ => simp [value,interpret,Preadditive.add_comp,Preadditive.comp_add,Linear.smul_comp,
      Linear.comp_smul, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight]

/-- The symmetric monoidal evaluation functor on oriented words. -/
def evaluate : Word t σ ⥤ C where
  obj w := interpret X Y w.boundary
  map := Quotient.lift (value X Y form) (fun _ _ h => value_eq X Y form dim signed h)
  map_id := by intros; rfl
  map_comp := by rintro _ _ _ ⟨f⟩ ⟨g⟩; rfl

instance : (evaluate X Y form dim signed).Additive where
  map_add := by rintro _ _ ⟨f⟩ ⟨g⟩; rfl

instance : (evaluate X Y form dim signed).Linear k where
  map_smul := by rintro _ _ ⟨f⟩ r; rfl

instance : (evaluate X Y form dim signed).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by
      rintro _ _ ⟨f⟩ y
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact (tensorHom_id _ _).symm
    μIso_hom_natural_right := by
      rintro _ _ x ⟨f⟩
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact (id_tensorHom _ _).symm
    associativity := by
      intros
      simp only [Iso.refl_hom, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
      rfl
    left_unitality := by
      intros
      simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
      rfl
    right_unitality := by
      intros
      simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
      rfl }

instance : (evaluate X Y form dim signed).Braided where
  braided := by
    intro a b
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

end CatLib.OrientedBrauer
