/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:34:26 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Tangles

/-! # Symmetric tensor structure and the generating dual pair -/

@[expose] public section
namespace CatLib.OrientedBrauer
set_option backward.isDefEq.respectTransparency false
open CategoryTheory MonoidalCategory
universe v
variable {k : Type v} [CommRing k] {t : k} {σ : Option k}

/-- Horizontal juxtaposition. -/
def parallel {x y z w : Word t σ} : (x ⟶ y) → (z ⟶ w) →
    ((⟨.tensor x.boundary z.boundary⟩ : Word t σ) ⟶ ⟨.tensor y.boundary w.boundary⟩) :=
  Quotient.map₂ Term.parallel (fun _ _ h _ _ j => Rel.parallel h j)

instance : MonoidalCategoryStruct (Word t σ) where
  tensorObj x y := ⟨.tensor x.boundary y.boundary⟩
  tensorHom := parallel
  whiskerLeft x _ _ f := parallel (𝟙 x) f
  whiskerRight f y := parallel f (𝟙 y)
  tensorUnit := ⟨.empty⟩
  associator _ _ _ := ⟨diagram (.assoc _ _ _), diagram (.unassoc _ _ _),
    sound (.assoc_inv _ _ _), sound (.inv_assoc _ _ _)⟩
  leftUnitor _ := ⟨diagram (.left _),diagram (.unleft _),sound (.left_inv _),sound (.inv_left _)⟩
  rightUnitor _ := ⟨diagram (.right _),diagram (.unright _),sound (.right_inv _),sound (.inv_right _)⟩

instance : MonoidalCategory (Word t σ) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun x y => sound (.tensor_id _ _))
  (id_tensorHom := by intros; rfl)
  (tensorHom_id := by intros; rfl)
  (tensorHom_comp_tensorHom := by
    rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩ ⟨i⟩
    exact sound (.interchange f g h i))
  (associator_naturality := by
    rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact sound (.assoc_nat f g h))
  (leftUnitor_naturality := by rintro _ _ ⟨f⟩; exact sound (.left_nat f))
  (rightUnitor_naturality := by rintro _ _ ⟨f⟩; exact sound (.right_nat f))
  (pentagon := fun _ _ _ _ => sound (.pentagon _ _ _ _))
  (triangle := fun _ _ => sound (.triangle _ _))

instance : MonoidalPreadditive (Word t σ) where
  whiskerLeft_zero := by intros; exact sound (.tensor_zero _ _ _)
  zero_whiskerRight := by intros; exact sound (.zero_tensor _ _ _)
  whiskerLeft_add := by rintro _ _ _ ⟨f⟩ ⟨g⟩; exact sound (.tensor_add _ f g)
  add_whiskerRight := by rintro _ _ _ ⟨f⟩ ⟨g⟩; exact sound (.add_tensor f g _)

instance : MonoidalLinear k (Word t σ) where
  whiskerLeft_smul := by rintro _ _ _ r ⟨f⟩; exact sound (.tensor_smul _ r f)
  smul_whiskerRight := by rintro r _ _ ⟨f⟩ _; exact sound (.smul_tensor r f _)

instance : SymmetricCategory (Word t σ) where
  braiding x y := ⟨diagram (.cross _ _),diagram (.cross _ _),
    sound (.cross_inv _ _), sound (.cross_inv _ _)⟩
  braiding_naturality_right := by
    rintro _ _ _ ⟨f⟩
    exact sound (.cross_nat (.ident _) f)
  braiding_naturality_left := by
    rintro _ _ ⟨f⟩ _
    exact sound (.cross_nat f (.ident _))
  hexagon_forward _ _ _ := sound (.hexagon _ _ _)
  hexagon_reverse _ _ _ := sound (.hexagon_rev _ _ _)
  symmetry _ _ := sound (.cross_inv _ _)

instance (t : k) (σ : Option k) : ExactPairing (positive t σ) (negative t σ) where
  coevaluation' := diagram .cup
  evaluation' := diagram .cap
  coevaluation_evaluation' := sound .snake_down
  evaluation_coevaluation' := sound .snake_up

theorem circle (t : k) (σ : Option k) :
    η_ (positive t σ) (negative t σ) ≫ (β_ _ _).hom ≫ ε_ (positive t σ) (negative t σ) =
      t • 𝟙 (𝟙_ (Word t σ)) :=
  sound .circle

/-- The nondegenerate form as an isomorphism to the dual strand. -/
def formIso (t : k) (h : σ.isSome) : positive t σ ≅ negative t σ :=
  ⟨diagram (.form h), diagram (.unform h), sound (.form_inv h), sound (.inv_form h)⟩

/-- The sign controls symmetry of the induced pairing. -/
theorem signed (t : k) (h : σ.isSome) :
    (β_ (positive t σ) (positive t σ)).hom ≫
      ((formIso t h).hom ⊗ₘ 𝟙 _) ≫ ε_ (positive t σ) (negative t σ) =
      σ.get h • (((formIso t h).hom ⊗ₘ 𝟙 _) ≫ ε_ (positive t σ) (negative t σ)) :=
  sound (.signed h)

end CatLib.OrientedBrauer
