/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:08:22 +08:00
-/
module

public import CatLib.TensorCategory.TensorStructure

/-!
# Tensoring a self-extension of the unit

For EGNO 4.4.1, an extension `𝟙 ⟶ V ⟶ 𝟙` induces an extension `X ⟶ V ⊗ X ⟶ X`.
The two ways to insert a map out of the unit agree by interchange and the unit axioms.
These identities do not need a braiding or any rigidity.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitExtension
open CategoryTheory MonoidalCategory

section
variable {C : Type*} [Category* C] [MonoidalCategory C] {V X Y : C}

/-- Tensor the inclusion on the right by `X` and identify `𝟙 ⊗ X` with `X`. -/
def incl (i : 𝟙_ C ⟶ V) (X : C) : X ⟶ V ⊗ X := (λ_ X).inv ≫ i ▷ X

/-- Tensor the quotient on the right by `X` and remove the unit. -/
def proj (q : V ⟶ 𝟙_ C) (X : C) : V ⊗ X ⟶ X := q ▷ X ≫ (λ_ X).hom

/-- Insert the map `b` into a new tensor factor on the right of `V`. -/
def insert (b : 𝟙_ C ⟶ X) : V ⟶ V ⊗ X := (ρ_ V).inv ≫ V ◁ b

@[reassoc] theorem incl_naturality (i : 𝟙_ C ⟶ V) (f : X ⟶ Y) :
    incl i X ≫ V ◁ f = f ≫ incl i Y := by
  rw [incl, incl, Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

@[reassoc] theorem proj_naturality (q : V ⟶ 𝟙_ C) (f : X ⟶ Y) :
    V ◁ f ≫ proj q Y = proj q X ≫ f := by
  rw [proj, proj, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

@[reassoc] theorem insert_proj (b : 𝟙_ C ⟶ X) (q : V ⟶ 𝟙_ C) :
    insert b ≫ proj q X = q ≫ b := by
  rw [insert, proj, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality,
    unitors_equal, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

@[reassoc] theorem i_insert (i : 𝟙_ C ⟶ V) (b : 𝟙_ C ⟶ X) :
    i ≫ insert b = b ≫ incl i X := by
  rw [insert, incl, rightUnitor_inv_naturality_assoc, ← whisker_exchange,
    leftUnitor_inv_naturality_assoc, unitors_inv_equal]

@[reassoc] theorem insert_naturality (b : 𝟙_ C ⟶ X) (f : X ⟶ Y) :
    insert b ≫ V ◁ f = insert (b ≫ f) := by
  rw [insert, insert, whiskerLeft_comp, Category.assoc]

end

section
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    {V X : C}

@[simp] theorem insert_zero : insert (V := V) (0 : 𝟙_ C ⟶ X) = 0 := by simp [insert]

@[reassoc] theorem incl_proj {i : 𝟙_ C ⟶ V} {q : V ⟶ 𝟙_ C} (w : i ≫ q = 0) (X : C) :
    incl i X ≫ proj q X = 0 := by
  rw [incl, proj, Category.assoc, ← comp_whiskerRight_assoc, w]
  simp

end

section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C] {V : C}

include k in
/-- Tensoring the short exact sequence by `X` and transporting both end terms
along the left unitor gives the claimed self-extension of `X`. -/
theorem shortExact {i : 𝟙_ C ⟶ V} {q : V ⟶ 𝟙_ C} {w : i ≫ q = 0} (X : C)
    (h : (ShortComplex.mk i q w).ShortExact) :
    (ShortComplex.mk (incl i X) (proj q X) (incl_proj w X)).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ (MultiringCategory.exact_right (k := k) X _ h)
  refine ShortComplex.isoMk (λ_ X) (Iso.refl _) (λ_ X) ?_ ?_
  · change (λ_ X).hom ≫ incl i X = i ▷ X ≫ 𝟙 _
    simp [incl]
  · change 𝟙 _ ≫ proj q X = q ▷ X ≫ (λ_ X).hom
    rw [Category.id_comp, proj]

end
end CatLib.UnitExtension
