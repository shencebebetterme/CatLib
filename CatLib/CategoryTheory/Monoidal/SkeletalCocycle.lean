module

public import CatLib.GroupTheory.AssociatorCoboundary
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.CategoryTheory.Groupoid

/-! # The skeletal monoidal groupoid of a three-cocycle (EGNO 2.3.8, 2.6.1)

There is one object for each degree, with automorphism group `A`, and
no arrows between different degrees. The two unitors are retained even
when the associator cocycle has not been normalized. This construction
uses arbitrary groups with trivial action on the abelian coefficient group.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

variable {G H A : Type*} [Group G] [Group H] [CommGroup A]

/-- The objects of `C_G^ω(A)`. The cocycle fixes the associator, so it is
part of the type of the category. -/
@[ext] structure SkeletalCocycle (ω : G → G → G → A) (_hω : IsAssociatorCocycle ω) where
  /-- The degree of the object `δ_g`. -/
  degree : G

namespace SkeletalCocycle
variable {ω : G → G → G → A} {hω : IsAssociatorCocycle ω}

local notation "D" => SkeletalCocycle ω hω

/-- An arrow exists only between equal degrees, and is determined by its scalar. -/
@[ext] structure Hom (X Y : D) where
  eq : X = Y
  scalar : A

instance groupoid : Groupoid D where
  Hom := Hom
  id _ := ⟨rfl, 1⟩
  comp f g := ⟨f.eq.trans g.eq, f.scalar * g.scalar⟩
  id_comp f := Hom.ext (one_mul f.scalar)
  comp_id f := Hom.ext (mul_one f.scalar)
  assoc f g h := Hom.ext (mul_assoc f.scalar g.scalar h.scalar)
  inv f := ⟨f.eq.symm, f.scalar⁻¹⟩
  inv_comp f := Hom.ext (inv_mul_cancel f.scalar)
  comp_inv f := Hom.ext (mul_inv_cancel f.scalar)

variable {X Y Z : SkeletalCocycle ω hω}

@[simp] theorem scalar_id (X : D) : Hom.scalar (𝟙 X) = 1 := rfl

@[simp] theorem scalar_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.scalar (f ≫ g) = Hom.scalar f * Hom.scalar g := rfl

@[simp] theorem scalar_eqToHom (e : X = Y) : (eqToHom e).scalar = 1 := by
  subst Y
  rfl

theorem skeletal (hω : IsAssociatorCocycle ω) : Skeletal (SkeletalCocycle ω hω) :=
  fun _ _ e => e.some.hom.eq

/-- The isomorphism with the specified coefficient. -/
def scalarIso (e : X = Y) (a : A) : X ≅ Y where
  hom := ⟨e, a⟩
  inv := ⟨e.symm, a⁻¹⟩
  hom_inv_id := Hom.ext (mul_inv_cancel a)
  inv_hom_id := Hom.ext (inv_mul_cancel a)

@[simp] theorem scalarIso_hom (e : X = Y) (a : A) : (scalarIso e a).hom.scalar = a := rfl

/-- The tensor multiplies degrees and scalars. The unnormalized unitors
are the ones in EGNO Exercise 2.3.9. -/
instance monoidalStruct : MonoidalCategoryStruct D where
  tensorObj X Y := ⟨X.degree * Y.degree⟩
  whiskerLeft X _ _ f := ⟨congrArg (fun Y : D => (⟨X.degree * Y.degree⟩ : D)) f.eq, f.scalar⟩
  whiskerRight f Y := ⟨congrArg (fun X : D => (⟨X.degree * Y.degree⟩ : D)) f.eq, f.scalar⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := scalarIso (SkeletalCocycle.ext (mul_assoc X.degree Y.degree Z.degree))
    (ω X.degree Y.degree Z.degree)
  leftUnitor X := scalarIso (SkeletalCocycle.ext (one_mul X.degree)) (ω 1 1 X.degree)⁻¹
  rightUnitor X := scalarIso (SkeletalCocycle.ext (mul_one X.degree)) (ω X.degree 1 1)

@[simp] theorem degree_tensor (X Y : D) : (X ⊗ Y).degree = X.degree * Y.degree := rfl

@[simp] theorem degree_unit : (𝟙_ D).degree = 1 := rfl

@[simp] theorem scalar_whiskerLeft (X : D) (f : Y ⟶ Z) : (X ◁ f).scalar = f.scalar := rfl

@[simp] theorem scalar_whiskerRight (f : X ⟶ Y) (Z : D) : (f ▷ Z).scalar = f.scalar := rfl

@[simp] theorem scalar_tensor {W : D} (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g).scalar = f.scalar * g.scalar := rfl

@[simp] theorem scalar_associator (X Y Z : D) :
    (α_ X Y Z).hom.scalar = ω X.degree Y.degree Z.degree := rfl

@[simp] theorem scalar_leftUnitor (X : D) :
    (λ_ X).hom.scalar = (ω 1 1 X.degree)⁻¹ := rfl

@[simp] theorem scalar_rightUnitor (X : D) :
    (ρ_ X).hom.scalar = ω X.degree 1 1 := rfl

instance monoidalCategory : MonoidalCategory D where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := Hom.ext (one_mul (1 : A))
  tensorHom_comp_tensorHom f g i j := by
    apply Hom.ext
    simp only [scalar_comp, scalar_tensor]
    ac_rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f g i := by
    apply Hom.ext
    simp only [scalar_comp, scalar_tensor, scalar_associator, f.eq, g.eq, i.eq]
    ac_rfl
  leftUnitor_naturality f := by
    apply Hom.ext
    simp only [scalar_comp, scalar_whiskerLeft, scalar_leftUnitor, f.eq, mul_comm]
  rightUnitor_naturality f := by
    apply Hom.ext
    simp only [scalar_comp, scalar_whiskerRight, scalar_rightUnitor, f.eq, mul_comm]
  pentagon W X Y Z := by
    apply Hom.ext
    simpa only [scalar_comp, scalar_whiskerRight, scalar_whiskerLeft, scalar_associator,
      degree_tensor, mul_assoc] using (hω W.degree X.degree Y.degree Z.degree).symm
  triangle X Y := Hom.ext (hω.unit_scalars X.degree Y.degree)

variable {η : H → H → H → A} (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)
    (f : G →* H)

/-- The underlying functor acts on degrees by `f` and fixes `A` on arrows. -/
def functor : SkeletalCocycle ω hω ⥤ SkeletalCocycle η hη where
  obj X := ⟨f X.degree⟩
  map p := ⟨congrArg (fun X : SkeletalCocycle ω hω => (⟨f X.degree⟩ : SkeletalCocycle η hη)) p.eq, p.scalar⟩

@[simp] theorem functor_obj_degree (X : SkeletalCocycle ω hω) :
    ((functor hω hη f).obj X).degree = f X.degree := rfl

@[simp] theorem functor_map_scalar {X Y : SkeletalCocycle ω hω} (p : X ⟶ Y) :
    ((functor hω hη f).map p).scalar = p.scalar := rfl

instance faithful : (functor hω hη f).Faithful where
  map_injective h := by
    have eq := congrArg Hom.scalar h
    exact Hom.ext eq

/-- A natural transformation, even without any monoidality condition,
forces equality of the maps on degrees. -/
theorem eq_of_natTrans {g : G →* H} (t : functor hω hη f ⟶ functor hω hη g) : f = g := by
  ext a
  exact congrArg degree (t.app ⟨a⟩).eq

/-- The coefficient-fixing functor is an equivalence precisely for a group
isomorphism on degrees. -/
theorem isEquivalence_iff : (functor hω hη f).IsEquivalence ↔ Function.Bijective f := by
  let F := functor hω hη f
  constructor
  · intro h
    constructor
    · intro a b hab
      let p : F.obj ⟨a⟩ ⟶ F.obj ⟨b⟩ := ⟨SkeletalCocycle.ext hab, 1⟩
      exact congrArg degree (F.preimage p).eq
    · intro b
      exact ⟨(F.objPreimage ⟨b⟩).degree, congrArg degree (F.objObjPreimageIso ⟨b⟩).hom.eq⟩
  · intro h
    have : F.Full := by
      constructor
      intro X Y p
      exact ⟨⟨SkeletalCocycle.ext (h.1 (congrArg degree p.eq)), p.scalar⟩, Hom.ext rfl⟩
    have : F.EssSurj := by
      constructor
      intro Y
      obtain ⟨a, ha⟩ := h.2 Y.degree
      exact ⟨⟨a⟩, ⟨scalarIso (SkeletalCocycle.ext ha) 1⟩⟩
    exact (show F.IsEquivalence from {})

variable {hω hη}

/-- The convention of §2.6 keeps the given copy of `A` fixed on arrows.
For a general monoidal functor this is an additional condition. -/
def FixesCoefficients (F : SkeletalCocycle ω hω ⥤ SkeletalCocycle η hη) : Prop :=
  ∀ {X Y} (p : X ⟶ Y), (F.map p).scalar = p.scalar

theorem functor_fixesCoefficients : FixesCoefficients (functor hω hη f) := fun _ => rfl

variable (F : SkeletalCocycle ω hω ⥤ SkeletalCocycle η hη) [F.Monoidal]

/-- The map on degrees is multiplicative by the unit and tensor comparisons. -/
def degreeHom : G →* H where
  toFun a := (F.obj ⟨a⟩).degree
  map_one' := (congrArg degree (Functor.LaxMonoidal.ε F).eq).symm
  map_mul' a b := (congrArg degree (Functor.LaxMonoidal.μ F ⟨a⟩ ⟨b⟩).eq).symm

/-- No other data on the underlying functor remain when the coefficients
are fixed, since the categories are skeletal. -/
theorem eq_functor (h : FixesCoefficients F) : F = functor hω hη (degreeHom F) := by
  refine Functor.ext (fun X => rfl) ?_
  intro X Y p
  apply Hom.ext
  change (F.map p).scalar = (1 : A) * (p.scalar * 1)
  rw [h p, one_mul, mul_one]

end SkeletalCocycle
end CatLib
