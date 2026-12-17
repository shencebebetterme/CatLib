/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:55:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import CatLib.CategoryTheory.Monoidal.InvertibleObjects
public import CatLib.GroupTheory.TwistedCohomology
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Skeletal

/-!
# The categorical group of a group, a module and a three-cocycle

EGNO 2.11.5, with the published correction. The tensor product of arrows
of degrees `g` and `h` has scalar `a * ρ g b`. This gives the twisted
pentagon (2.53). The cocycle need not be normalized.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory

variable {G A : Type*} [Group G] [CommGroup A] {ρ : G →* MulAut A} {ω : G → G → G → A}

/-- The triangle equation follows from the cocycle equation evaluated at
the two middle units. -/
theorem IsTwistedThreeCocycle.unit_scalars (hω : IsTwistedThreeCocycle ρ ω) (a b : G) :
    ω a 1 b * ρ a ((ω 1 1 b)⁻¹) = ω a 1 1 := by
  have h := hω a 1 1 b
  simp only [one_mul, mul_one] at h
  have e : ω a 1 b = ω a 1 1 * ρ a (ω 1 1 b) :=
    mul_left_cancel (a := ω a 1 b) (h.trans (by ac_rfl))
  rw [map_inv, e, mul_inv_cancel_right]

/-- The skeletal model `C_G^ω(A)` for the action `ρ` of `G` on `A`. -/
@[ext] structure CategoricalGroupModel (ρ : G →* MulAut A) (ω : G → G → G → A)
    (_hω : IsTwistedThreeCocycle ρ ω) where
  /-- The degree labels the object. -/
  degree : G

namespace CategoricalGroupModel
variable {hω : IsTwistedThreeCocycle ρ ω}

local notation "D" => CategoricalGroupModel ρ ω hω

/-- Objects of different degrees admit no arrows. At each degree the
automorphism group is a copy of the abelian coefficient group. -/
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

variable {X Y Z : CategoricalGroupModel ρ ω hω}

@[simp] theorem scalar_id (X : D) : Hom.scalar (𝟙 X) = 1 := rfl

@[simp] theorem scalar_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).scalar = f.scalar * g.scalar := rfl

@[simp] theorem scalar_eqToHom (e : X = Y) : (eqToHom e).scalar = 1 := by
  subst Y
  rfl

theorem skeletal (hω : IsTwistedThreeCocycle ρ ω) : Skeletal (CategoricalGroupModel ρ ω hω) :=
  fun _ _ e => e.some.hom.eq

/-- An isomorphism with the prescribed scalar. -/
def scalarIso (e : X = Y) (a : A) : X ≅ Y where
  hom := ⟨e, a⟩
  inv := ⟨e.symm, a⁻¹⟩
  hom_inv_id := Hom.ext (mul_inv_cancel a)
  inv_hom_id := Hom.ext (inv_mul_cancel a)

@[simp] theorem scalarIso_hom (e : X = Y) (a : A) : (scalarIso e a).hom.scalar = a := rfl

/-- Left whiskering acts on the coefficient. Right whiskering keeps it fixed. -/
instance monoidalStruct : MonoidalCategoryStruct D where
  tensorObj X Y := ⟨X.degree * Y.degree⟩
  whiskerLeft X _ _ f :=
    ⟨congrArg (fun Y : D => (⟨X.degree * Y.degree⟩ : D)) f.eq, ρ X.degree f.scalar⟩
  whiskerRight f Y := ⟨congrArg (fun X : D => (⟨X.degree * Y.degree⟩ : D)) f.eq, f.scalar⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := scalarIso (CategoricalGroupModel.ext (mul_assoc X.degree Y.degree Z.degree))
    (ω X.degree Y.degree Z.degree)
  leftUnitor X := scalarIso (CategoricalGroupModel.ext (one_mul X.degree)) (ω 1 1 X.degree)⁻¹
  rightUnitor X := scalarIso (CategoricalGroupModel.ext (mul_one X.degree)) (ω X.degree 1 1)

@[simp] theorem degree_tensor (X Y : D) : (X ⊗ Y).degree = X.degree * Y.degree := rfl

@[simp] theorem degree_unit : (𝟙_ D).degree = 1 := rfl

@[simp] theorem scalar_whiskerLeft (X : D) (f : Y ⟶ Z) :
    (X ◁ f).scalar = ρ X.degree f.scalar := rfl

@[simp] theorem scalar_whiskerRight (f : X ⟶ Y) (Z : D) : (f ▷ Z).scalar = f.scalar := rfl

@[simp] theorem scalar_tensor {W : D} (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g).scalar = f.scalar * ρ Y.degree g.scalar := rfl

@[simp] theorem scalar_associator (X Y Z : D) :
    (α_ X Y Z).hom.scalar = ω X.degree Y.degree Z.degree := rfl

@[simp] theorem scalar_leftUnitor (X : D) :
    (λ_ X).hom.scalar = (ω 1 1 X.degree)⁻¹ := rfl

@[simp] theorem scalar_rightUnitor (X : D) :
    (ρ_ X).hom.scalar = ω X.degree 1 1 := rfl

instance monoidalCategory : MonoidalCategory D where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := Hom.ext (by simp)
  tensorHom_comp_tensorHom f g i j := by
    apply Hom.ext
    simp only [scalar_comp, scalar_tensor, map_mul, i.eq]
    ac_rfl
  whiskerLeft_id _ _ := Hom.ext (by simp)
  id_whiskerRight _ _ := rfl
  associator_naturality f g i := by
    apply Hom.ext
    simp only [scalar_comp, scalar_tensor, scalar_associator, degree_tensor,
      map_mul, MulAut.mul_apply, f.eq, g.eq, i.eq]
    ac_rfl
  leftUnitor_naturality f := by
    apply Hom.ext
    simp [f.eq, mul_comm]
  rightUnitor_naturality f := by
    apply Hom.ext
    simp [f.eq, mul_comm]
  pentagon W X Y Z := by
    apply Hom.ext
    simpa only [scalar_comp, scalar_whiskerRight, scalar_whiskerLeft, scalar_associator,
      degree_tensor, mul_assoc] using (hω W.degree X.degree Y.degree Z.degree).symm
  triangle X Y := Hom.ext (hω.unit_scalars X.degree Y.degree)

/-- The inverse degree is a two-sided tensor inverse. -/
def inverse (X : D) : D := ⟨X.degree⁻¹⟩

def tensorInverseIso (X : D) : X ⊗ inverse X ≅ 𝟙_ D :=
  scalarIso (CategoricalGroupModel.ext (mul_inv_cancel X.degree)) 1

def inverseTensorIso (X : D) : inverse X ⊗ X ≅ 𝟙_ D :=
  scalarIso (CategoricalGroupModel.ext (inv_mul_cancel X.degree)) 1

/-- The two tensor inverses give duals via adjointification. -/
instance rigidCategory : RigidCategory D where
  rightDual X := { rightDual := inverse X
                   exact := exactPairingOfTensorInverse (tensorInverseIso X).symm (inverseTensorIso X) }
  leftDual X := { leftDual := inverse X
                  exact := exactPairingOfTensorInverse (inverseTensorIso X).symm (tensorInverseIso X) }

/-- Every twisted three-cocycle gives a categorical group. -/
theorem isCategoricalGroup (hω : IsTwistedThreeCocycle ρ ω) :
    IsCategoricalGroup (CategoricalGroupModel ρ ω hω) where
  groupoid := inferInstance
  invertible X := ⟨inverse X, ⟨tensorInverseIso X⟩, ⟨inverseTensorIso X⟩⟩

section Functor

variable {H B : Type*} [Group H] [CommGroup B] {σ : H →* MulAut B} {η : H → H → H → B}
    (hω : IsTwistedThreeCocycle ρ ω) (hη : IsTwistedThreeCocycle σ η)
    (f : G →* H) (φ : A →* B)

/-- A map on degrees and a map on scalars define the underlying functor.
Compatibility of the actions enters when equipping it with a tensorator. -/
def functor : CategoricalGroupModel ρ ω hω ⥤ CategoricalGroupModel σ η hη where
  obj X := ⟨f X.degree⟩
  map p := ⟨congrArg (fun X : CategoricalGroupModel ρ ω hω =>
    (⟨f X.degree⟩ : CategoricalGroupModel σ η hη)) p.eq, φ p.scalar⟩
  map_id _ := Hom.ext (map_one φ)
  map_comp p q := Hom.ext (map_mul φ p.scalar q.scalar)

@[simp] theorem functor_obj_degree (X : CategoricalGroupModel ρ ω hω) :
    ((functor hω hη f φ).obj X).degree = f X.degree := rfl

@[simp] theorem functor_map_scalar {X Y : CategoricalGroupModel ρ ω hω} (p : X ⟶ Y) :
    ((functor hω hη f φ).map p).scalar = φ p.scalar := rfl

/-- An equivalence must biject both the degrees and their automorphism groups. -/
theorem isEquivalence_iff : (functor hω hη f φ).IsEquivalence ↔
    Function.Bijective f ∧ Function.Bijective φ := by
  let F := functor hω hη f φ
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro a b hab
      let p : F.obj ⟨a⟩ ⟶ F.obj ⟨b⟩ := ⟨CategoricalGroupModel.ext hab, 1⟩
      exact congrArg degree (F.preimage p).eq
    · intro b
      exact ⟨(F.objPreimage ⟨b⟩).degree, congrArg degree (F.objObjPreimageIso ⟨b⟩).hom.eq⟩
    · intro a b hab
      let X : CategoricalGroupModel ρ ω hω := ⟨1⟩
      let p : X ⟶ X := ⟨rfl, a⟩
      let q : X ⟶ X := ⟨rfl, b⟩
      exact congrArg Hom.scalar (F.map_injective (show F.map p = F.map q from Hom.ext hab))
    · intro b
      let X : CategoricalGroupModel ρ ω hω := ⟨1⟩
      let p : F.obj X ⟶ F.obj X := ⟨rfl, b⟩
      exact ⟨(F.preimage p).scalar, congrArg Hom.scalar (F.map_preimage p)⟩
  · rintro ⟨hf, hφ⟩
    have : F.Faithful := by
      constructor
      intro X Y p q e
      exact Hom.ext (hφ.1 (congrArg Hom.scalar e))
    have : F.Full := by
      constructor
      intro X Y p
      obtain ⟨a, ha⟩ := hφ.2 p.scalar
      exact ⟨⟨CategoricalGroupModel.ext (hf.1 (congrArg degree p.eq)), a⟩, Hom.ext ha⟩
    have : F.EssSurj := by
      constructor
      intro Y
      obtain ⟨a, ha⟩ := hf.2 Y.degree
      exact ⟨⟨a⟩, ⟨scalarIso (CategoricalGroupModel.ext ha) 1⟩⟩
    exact (show F.IsEquivalence from {})

/-- The underlying equivalence for an isomorphism of degrees and of coefficients. -/
def equivalence (f : G ≃* H) (φ : A ≃* B) :
    CategoricalGroupModel ρ ω hω ≌ CategoricalGroupModel σ η hη :=
  have := (isEquivalence_iff hω hη f.toMonoidHom φ.toMonoidHom).mpr ⟨f.bijective, φ.bijective⟩
  (functor hω hη f.toMonoidHom φ.toMonoidHom).asEquivalence

end Functor

end CategoricalGroupModel
end CatLib
