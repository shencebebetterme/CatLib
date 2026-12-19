/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:12:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Prepend
public import CatLib.TensorCategory.Pivotal.Cover.Words
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Finite

/-! # The universal coefficients of a tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Centralizer
open CategoryTheory MonoidalCategory Category FusionCenter PivotalPair
open scoped CategoryTheory.Prod
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (Q : Centralizer (𝟭 C))
set_option maxHeartbeats 600000
set_option quotPrecheck false
local notation "F" => (Q (𝟙_ C)).obj
set_option backward.isDefEq.respectTransparency false

/-- The free central object on the unit, with its universal coaction. -/
def coefficient : Universal (𝟭 C) (𝟭 C) :=
  (Q (𝟙_ C)).pre (MonoidalCategory.leftUnitorNatIso C).symm

theorem coefficient_app (X : C) :
    Q.coefficient.part.app X = (λ_ X).inv ≫ Q.adjunction.unit.app (𝟙_ C) ▷ X ≫
      ((Q.free.obj (𝟙_ C)).2.β X).hom := by
  change (λ_ X).inv ≫ (Q (𝟙_ C)).part.app X = _
  have e : Q.adjunction.unit.app (𝟙_ C) = Q.rel.unit (𝟙_ C) := by
    rw [adjunction,Adjunction.comp_unit_app]
    exact comp_id _
  rw [e]
  exact congrArg ((λ_ X).inv ≫ ·) (Q.rel.unit_crossing (𝟙_ C) X).symm

/-- Crossing a suffix produces the coefficient for the whole tensor product. -/
theorem through_eq (X Y : C) :
    Q.coefficient.through (Q.free.obj (𝟙_ C)).2 X Y =
      Q.coefficient.part.app (X ⊗ Y) ≫ (α_ X Y F).hom := by
  change ((λ_ X).inv ≫ (Q (𝟙_ C)).part.app X) ▷ Y ≫ (α_ X F Y).hom ≫
    X ◁ Q.rel.crossing (𝟙_ C) Y = ((λ_ _).inv ≫ (Q (𝟙_ C)).part.app (X ⊗ Y)) ≫ _
  rw [comp_whiskerRight,assoc]
  erw [Q.rel.cross (𝟙_ C) X Y]
  change (λ_ X).inv ▷ Y ≫ ((α_ (𝟙_ C) X Y).hom ≫ (𝟙_ C) ◁ 𝟙 (X ⊗ Y)) ≫
    (Q (𝟙_ C)).part.app (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) ▷ F ≫ (α_ X Y F).hom = _
  simp only [whiskerLeft_id,id_whiskerRight,comp_id,assoc]
  monoidal

def Arguments (C : Type u) : ℕ → Type u
  | 0 => C
  | m+1 => C × Arguments C m

instance argumentsCategory (C : Type u) [Category.{v} C] : ∀ m, Category.{v} (Arguments C m)
  | 0 => inferInstanceAs (Category.{v} C)
  | m+1 =>
    letI := argumentsCategory C m
    inferInstanceAs (Category.{v} (C × Arguments C m))

/-- Right-associated product on m+1 variables. -/
def product (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    ∀ m, Arguments C m ⥤ C
  | 0 => 𝟭 C
  | m+1 => Universal.prepend (product C m)

def coefficients : ∀ m, Universal (product C m) (product C m)
  | 0 => Q.coefficient
  | m+1 => Q.coefficient.cons (Q.free.obj (𝟙_ C)).2 (coefficients m)

def word : ∀ m, (Q.coefficients m).obj ≅ tensorPowerObject F (m+1)
  | 0 => (ρ_ F).symm
  | m+1 => whiskerRightIso (word m) F ≪≫ append F (m+1)

theorem coefficients_cons (m : ℕ) (X : C) (w : Arguments C m) :
    (Q.coefficients (m+1)).part.app (X,w) =
      Q.coefficient.part.app (X ⊗ (product C m).obj w) ≫
        (α_ X ((product C m).obj w) F).hom ≫
        X ◁ ((Q.coefficients m).part.app w ▷ F ≫ (α_ _ _ _).hom) ≫
        (α_ X ((product C m).obj w) _).inv := by
  have h := Q.coefficient.cons_app (Q.free.obj (𝟙_ C)).2 (Q.coefficients m) X w
  rw [Q.through_eq,assoc] at h
  exact h

def phiEquiv (m : ℕ) :
    (tensorPowerObject F (m+1) ⟶ 𝟙_ C) ≃ (product C m ⟶ product C m) :=
  ((Q.word m).symm.homCongr (Iso.refl _)).trans <|
    ((Q.coefficients m).equiv (𝟙_ C)).trans <|
      (Iso.refl _).homCongr (Functor.isoWhiskerLeft (product C m)
        (MonoidalCategory.rightUnitorNatIso C) ≪≫ (product C m).rightUnitor)

theorem phiEquiv_app (m : ℕ) (f : tensorPowerObject F (m+1) ⟶ 𝟙_ C)
    (w : Arguments C m) :
    (Q.phiEquiv m f).app w =
      (Q.coefficients m).part.app w ≫ (product C m).obj w ◁ ((Q.word m).hom ≫ f) ≫
        (ρ_ ((product C m).obj w)).hom := by
  change 𝟙 _ ≫ ((_ ≫ (product C m).obj w ◁ ((Q.word m).hom ≫ f ≫ 𝟙 _)) ≫
    ((ρ_ _).hom ≫ 𝟙 _)) = _
  rw [id_comp,comp_id,comp_id,assoc]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Shimizu, Proposition 6.5. Evaluate a functional on the nested
coefficients of the successive suffixes of the input word. -/
def phi (m : ℕ) :
    (tensorPowerObject F (m+1) ⟶ 𝟙_ C) ≃ₗ[k] (product C m ⟶ product C m) where
  toEquiv := Q.phiEquiv m
  map_add' f g := by
    change Q.phiEquiv m (f+g) = Q.phiEquiv m f + Q.phiEquiv m g
    ext w
    simp only [NatTrans.app_add,phiEquiv_app,Preadditive.comp_add,Preadditive.add_comp,
      MonoidalPreadditive.whiskerLeft_add]
  map_smul' c f := by
    change Q.phiEquiv m (c • f) = c • Q.phiEquiv m f
    ext w
    simp only [NatTrans.app_smul,phiEquiv_app,Linear.comp_smul,Linear.smul_comp,
      MonoidalLinear.whiskerLeft_smul]

theorem phi_app (m : ℕ) (f : tensorPowerObject F (m+1) ⟶ 𝟙_ C)
    (w : Arguments C m) :
    (Q.phi k m f).app w =
      (Q.coefficients m).part.app w ≫ (product C m).obj w ◁ ((Q.word m).hom ≫ f) ≫
        (ρ_ ((product C m).obj w)).hom := Q.phiEquiv_app m f w

def finite (K : Type*) [Field K] (E : Type*) [Category* E]
    [FiniteMultitensorCategory K E] : Centralizer (𝟭 E) :=
  finiteRelative K (𝟭 E)

end CatLib.HopfDouble.Centralizer
