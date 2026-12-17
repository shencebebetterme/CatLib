/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:31:40 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.ThirdCohomology
public import CatLib.FusionCategory.Deformation.FunctorFirstOrder

/-!
# First-order deformation of associators

Fix the tensor bifunctor. Deform the associator to natural isomorphisms on
`C[ε] / (ε²)` satisfying the pentagon. An infinitesimal gauge has tensorator
`1 + εt` and acts by the associativity coherence square. Classes are precisely
`H³_DY(C)`. We use the unnormalized complex and do not fix unit constraints.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.1.
-/

@[expose] public section
noncomputable section

namespace CatLib.DavydovYetter

open CategoryTheory MonoidalCategory FirstOrder

set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- A natural associator on the first-order category with constant term `α`.
Only the associator varies, with the tensor bifunctor held fixed. -/
@[ext] structure AssociatorDeformation where
  iso : ∀ X Y Z : FirstOrder C, (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)
  reduces : ∀ X Y Z, base (iso X Y Z).hom = (α_ X.obj Y.obj Z.obj).hom
  natural : ∀ {X Y Z X' Y' Z' : FirstOrder C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (iso X' Y' Z').hom = (iso X Y Z).hom ≫ (f ⊗ₘ (g ⊗ₘ h))
  pentagon : ∀ W X Y Z, (iso W X Y).hom ▷ Z ≫ (iso W (X ⊗ Y) Z).hom ≫ W ◁ (iso X Y Z).hom =
    (iso (W ⊗ X) Y Z).hom ≫ (iso W X (Y ⊗ Z)).hom

namespace AssociatorDeformation

variable {C}

private theorem natural_tangent (d : AssociatorDeformation C)
    {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ tangent (d.iso ⟨X'⟩ ⟨Y'⟩ ⟨Z'⟩).hom =
      tangent (d.iso ⟨X⟩ ⟨Y⟩ ⟨Z⟩).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  have e := d.natural ((inclusion C).map f) ((inclusion C).map g) ((inclusion C).map h)
  simpa only [tangent_comp, tangent_tensor, base_tensor, base_inclusion, tangent_inclusion,
    MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero, add_zero, zero_add,
    Limits.zero_comp, Limits.comp_zero] using! congrArg tangent e

/-- The coefficient of `ε` is a natural transformation of curried triple products. -/
def variation (d : AssociatorDeformation C) : AssociatorCochain C where
  app X := {
    app Y := {
      app Z := tangent (d.iso ⟨X⟩ ⟨Y⟩ ⟨Z⟩).hom
      naturality := by
        intro Z Z' f
        simpa using d.natural_tangent (𝟙 X) (𝟙 Y) f }
    naturality := by
      intro Y Y' g
      ext Z
      simpa using d.natural_tangent (𝟙 X) g (𝟙 Z) }
  naturality := by
    intro X X' f
    ext Y Z
    simpa using d.natural_tangent f (𝟙 Y) (𝟙 Z)

@[simp] theorem variation_atTriple (d : AssociatorDeformation C) (X Y Z : C) :
    d.variation.atTriple X Y Z = tangent (d.iso ⟨X⟩ ⟨Y⟩ ⟨Z⟩).hom := rfl

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

/-- The `ε`-coefficient of the pentagon is `d₃ t = 0`. -/
theorem variation_closed (d : AssociatorDeformation C) : d₃ C k d.variation = 0 := by
  funext W X Y Z
  have e := congrArg tangent (d.pentagon ⟨W⟩ ⟨X⟩ ⟨Y⟩ ⟨Z⟩)
  simpa [d₃, d.reduces, sub_eq_zero, add_assoc] using! e

/-- The infinitesimal class before passing to gauge equivalence. -/
def cocycle (d : AssociatorDeformation C) : ThreeCocycles C k :=
  ⟨d.variation, d.variation_closed k⟩

/-- The invertible family `α + εt` with inverse `α⁻¹ - ε α⁻¹ t α⁻¹`. -/
def perturbed (t : AssociatorCochain C) (X Y Z : FirstOrder C) :
    (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) :=
  liftIso (α_ X.obj Y.obj Z.obj) (t.atTriple X.obj Y.obj Z.obj)

omit [MonoidalPreadditive C] in
@[simp] theorem base_perturbed (t : AssociatorCochain C) (X Y Z : FirstOrder C) :
    base (perturbed t X Y Z).hom = (α_ X.obj Y.obj Z.obj).hom := rfl

omit [MonoidalPreadditive C] in
@[simp] theorem tangent_perturbed (t : AssociatorCochain C) (X Y Z : FirstOrder C) :
    tangent (perturbed t X Y Z).hom = t.atTriple X.obj Y.obj Z.obj := rfl

/-- A three-cocycle determines an actual pentagon of natural isomorphisms over `ε² = 0`. -/
def deform (t : ThreeCocycles C k) : AssociatorDeformation C where
  iso := perturbed t.val
  reduces _ _ _ := rfl
  natural := by
    intro X Y Z X' Y' Z' f g h
    apply ext_hom
    · simp only [base_comp, base_tensor, base_perturbed, associator_naturality]
    · simp only [tangent_comp, base_tensor, tangent_tensor, base_perturbed, tangent_perturbed,
        MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
        Preadditive.comp_add, Preadditive.add_comp, associator_naturality,
        AssociatorCochain.natural]
      abel
  pentagon := by
    intro W X Y Z
    apply ext_hom
    · simp
    · have e := congrFun (congrFun (congrFun (congrFun
        (show d₃ C k t.val = 0 from t.property) W.obj) X.obj) Y.obj) Z.obj
      simpa [d₃, sub_eq_zero, add_assoc] using e

/-- First-order associators are precisely `ker d₃` before taking the quotient. -/
def cocycleEquiv : AssociatorDeformation C ≃ ThreeCocycles C k where
  toFun d := d.cocycle k
  invFun := deform k
  left_inv d := by
    apply AssociatorDeformation.ext
    funext X Y Z
    apply Iso.ext
    exact ext_hom (d.reduces X Y Z).symm rfl
  right_inv t := by
    apply Subtype.ext
    ext X Y Z
    rfl

/-- The tensor comparison `𝟙 + εt` of an infinitesimal change of gauge. -/
def gaugeTensor (t : TwoCochain (𝟭 C)) (X Y : FirstOrder C) : X ⊗ Y ≅ X ⊗ Y :=
  liftIso (Iso.refl _) (t.atTensor X.obj Y.obj)

omit [MonoidalPreadditive C] in
@[simp] theorem base_gaugeTensor (t : TwoCochain (𝟭 C)) (X Y : FirstOrder C) :
    base (gaugeTensor t X Y).hom = 𝟙 (X.obj ⊗ Y.obj) := rfl

omit [MonoidalPreadditive C] in
@[simp] theorem tangent_gaugeTensor (t : TwoCochain (𝟭 C)) (X Y : FirstOrder C) :
    tangent (gaugeTensor t X Y).hom = t.atTensor X.obj Y.obj := rfl

omit [MonoidalPreadditive C] in
/-- Gauge comparisons are natural for all first-order morphisms. -/
theorem gaugeTensor_natural (t : TwoCochain (𝟭 C)) {X Y X' Y' : FirstOrder C}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (gaugeTensor t X' Y').hom = (gaugeTensor t X Y).hom ≫ (f ⊗ₘ g) := by
  apply ext_hom
  · simp
  · simp only [tangent_comp, base_gaugeTensor, tangent_gaugeTensor, base_tensor]
    have e : (base f ⊗ₘ base g) ≫ t.atTensor X'.obj Y'.obj =
        t.atTensor X.obj Y.obj ≫ (base f ⊗ₘ base g) := t.natural (base f) (base g)
    rw [e, add_comm]
    exact congrArg (_ + ·) ((Category.comp_id (tangent (f ⊗ₘ g))).trans
      (Category.id_comp (tangent (f ⊗ₘ g))).symm)

/-- The two composites of the associativity diagram of a tensorator on the identity. -/
def Intertwines (x y : AssociatorDeformation C) (t : TwoCochain (𝟭 C)) : Prop :=
  ∀ X Y Z : FirstOrder C,
    (gaugeTensor t X Y).hom ▷ Z ≫ (gaugeTensor t (X ⊗ Y) Z).hom ≫ (x.iso X Y Z).hom =
      (y.iso X Y Z).hom ≫ X ◁ (gaugeTensor t Y Z).hom ≫ (gaugeTensor t X (Y ⊗ Z)).hom

/-- Gauge equivalence by a tensorator reducing to the identity. -/
def Gauge (x y : AssociatorDeformation C) : Prop := ∃ t, x.Intertwines y t

/-- Infinitesimal changes of gauge change the associator by precisely `d₂ t`. -/
theorem intertwines_iff (x y : AssociatorDeformation C) (t : TwoCochain (𝟭 C)) :
    x.Intertwines y t ↔ d₂ (𝟭 C) k t = x.variation - y.variation := by
  have eq (X Y Z : C) : ((gaugeTensor t ⟨X⟩ ⟨Y⟩).hom ▷ (⟨Z⟩ : FirstOrder C) ≫
      (gaugeTensor t (⟨X⟩ ⊗ ⟨Y⟩) ⟨Z⟩).hom ≫ (x.iso ⟨X⟩ ⟨Y⟩ ⟨Z⟩).hom =
      (y.iso ⟨X⟩ ⟨Y⟩ ⟨Z⟩).hom ≫ (⟨X⟩ : FirstOrder C) ◁ (gaugeTensor t ⟨Y⟩ ⟨Z⟩).hom ≫
      (gaugeTensor t ⟨X⟩ (⟨Y⟩ ⊗ ⟨Z⟩)).hom) ↔
      AssociatorCochain.atTriple (d₂ (𝟭 C) k t) X Y Z =
      x.variation.atTriple X Y Z - y.variation.atTriple X Y Z := by
    rw [d₂_identity, sub_eq_sub_iff_add_eq_add]
    have ex {U V : FirstOrder C} (f g : U ⟶ V) :
        f = g ↔ base f = base g ∧ tangent f = tangent g :=
      ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => ext_hom h.1 h.2⟩
    rw [ex]
    simp only [base_comp, tangent_comp, base_gaugeTensor, tangent_gaugeTensor, base_whiskerLeft,
      tangent_whiskerLeft, base_whiskerRight, tangent_whiskerRight, x.reduces, y.reduces,
      obj_tensor, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
      variation_atTriple, true_and, Preadditive.add_comp, Preadditive.comp_add]
    constructor <;> intro h <;> exact (by convert! h.symm using 1 <;> abel)
  constructor
  · intro h
    ext X Y Z
    exact (eq X Y Z).mp (h _ _ _)
  · intro h X Y Z
    apply (eq X.obj Y.obj Z.obj).mpr
    rw [h]
    rfl

/-- The class of the first-order part of a pentagon. -/
def deformationClass (x : AssociatorDeformation C) : H3 C k := classOf₃ C k (x.cocycle k)

theorem class_eq_iff_gauge (x y : AssociatorDeformation C) :
    x.deformationClass k = y.deformationClass k ↔ x.Gauge y := by
  rw [deformationClass, deformationClass, classOf₃_eq_iff]
  exact exists_congr fun t => (intertwines_iff k x y t).symm

/-- Orbits of first-order associators under changes of tensorator. -/
def gaugeSetoid : Setoid (AssociatorDeformation C) where
  r := Gauge
  iseqv := by
    refine ⟨fun x => (class_eq_iff_gauge k x x).mp rfl, ?_, ?_⟩
    · intro x y h
      exact (class_eq_iff_gauge k y x).mp ((class_eq_iff_gauge k x y).mpr h).symm
    · intro x y z h g
      exact (class_eq_iff_gauge k x z).mp (((class_eq_iff_gauge k x y).mpr h).trans
        ((class_eq_iff_gauge k y z).mpr g))

/-- First-order deformations of the associator up to gauge are classified by `H³_DY(C)`. -/
def classEquiv : Quotient (gaugeSetoid (C := C) k) ≃ H3 C k := by
  refine Equiv.ofBijective (Quotient.lift (deformationClass k)
    (fun x y h => (class_eq_iff_gauge k x y).mpr h)) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun a b h => Quotient.sound ((class_eq_iff_gauge k a b).mp h)
  · intro z
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (threeBoundaries C k) z
    obtain ⟨d, rfl⟩ := (cocycleEquiv (C := C) k).surjective v
    exact ⟨Quotient.mk _ d, rfl⟩

/-- If `H³_DY(C) = 0`, any two first-order associators differ by a gauge. -/
theorem rigidity_of_subsingleton_H3 [Subsingleton (H3 C k)] (x y : AssociatorDeformation C) :
    x.Gauge y := (class_eq_iff_gauge k x y).mp (Subsingleton.elim _ _)

end AssociatorDeformation

end CatLib.DavydovYetter
