/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:04:34 +08:00
-/
module

public import CatLib.TensorCategory.Extension.TensorAut
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # Monodromy of invertible objects

For a tensor-invertible object `X`, the monodromy on `X ⊗ U` descends
through the fully faithful functor `X ⊗ -` to an automorphism of `U`.
The hexagon makes these automorphisms monoidal in `U` and multiplicative
in `X`. These constructions work without linearity or semisimplicity.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§5, on the coefficient group of invertible central objects.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory
namespace CatLib.TensorIdentityAut
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The components satisfy `s_{U⊗V} = s_U ⊗ s_V`. -/
theorem app_tensor (s : TensorIdentityAut C) (U V : C) :
    s.app (U ⊗ V) = s.app U ⊗ₘ s.app V := by
  have h := (show s.val.asIso.hom.IsMonoidal from s.property).tensor U V
  change 𝟙 _ ≫ s.app (U ⊗ V) = (s.app U ⊗ₘ s.app V) ≫ 𝟙 _ at h
  simpa only [Category.id_comp, Category.comp_id] using h

/-- The two component maps pass through the two crossings in the
half-braiding hexagon independently. -/
theorem cross_tensor {X U V : C} (s : U ⟶ U) (t : V ⟶ V)
    (f : X ⊗ U ⟶ U ⊗ X) (g : X ⊗ V ⟶ V ⊗ X) :
    X ◁ (s ⊗ₘ t) ≫ (α_ X U V).inv ≫ f ▷ V ≫ (α_ U X V).hom ≫ U ◁ g ≫ (α_ U V X).inv =
    (α_ X U V).inv ≫ (X ◁ s ≫ f) ▷ V ≫ (α_ U X V).hom ≫ U ◁ (X ◁ t ≫ g) ≫
      (α_ U V X).inv := by
  calc
    _ = (α_ X U V).inv ≫ (X ◁ s) ▷ V ≫ ((X ⊗ U) ◁ t ≫ f ▷ V) ≫
        (α_ U X V).hom ≫ U ◁ g ≫ (α_ U V X).inv := by rw [tensorHom_def]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Twisting a half-braiding by `s` replaces `b_U` by `(X ◁ s_U) ≫ b_U`. -/
def twistHalfBraiding (s : TensorIdentityAut C) {X : C} (b : HalfBraiding X) : HalfBraiding X where
  β U := whiskerLeftIso X (s.val.asIso.app U) ≪≫ b.β U
  monoidal U V := by
    change X ◁ s.app (U ⊗ V) ≫ (b.β (U ⊗ V)).hom = _
    rw [s.app_tensor, b.monoidal]
    exact cross_tensor (s.app U) (s.app V) (b.β U).hom (b.β V).hom
  naturality {U V} f := by
    change X ◁ f ≫ X ◁ s.app V ≫ (b.β V).hom = (X ◁ s.app U ≫ (b.β U).hom) ≫ f ▷ X
    rw [← whiskerLeft_comp_assoc, s.naturality, whiskerLeft_comp, Category.assoc,
      b.naturality, Category.assoc]

/-- A tensor automorphism gives a central structure on the tensor unit. -/
def centralUnit (s : TensorIdentityAut C) : Center C :=
  ⟨𝟙_ C, s.twistHalfBraiding (𝟙_ (Center C)).2⟩

@[simp] theorem centralUnit_fst (s : TensorIdentityAut C) : s.centralUnit.1 = 𝟙_ C := rfl

variable [BraidedCategory C]

/-- In a braided category, the central lift of `s` is the negative
section at the unit, twisted by `s`. -/
theorem centralUnit_crossing (s : TensorIdentityAut C) (U : C) :
    (s.centralUnit.2.β U).hom = (𝟙_ C) ◁ s.app U ≫ (β_ U (𝟙_ C)).inv := by
  change (𝟙_ C) ◁ s.app U ≫ (λ_ U).hom ≫ (ρ_ U).inv = _
  simp

variable {X : C}

/-- Cancel the invertible left tensor factor in the double braiding on `X ⊗ U`. -/
def monodromyIso (hx : IsTensorInvertible X) (U : C) : U ≅ U :=
  letI := hx.isEquivalence_tensorLeft
  (tensorLeft X).preimageIso (doubleBraiding X U)

theorem monodromyIso_spec (hx : IsTensorInvertible X) (U : C) :
    X ◁ (monodromyIso hx U).hom = (doubleBraiding X U).hom := by
  let := hx.isEquivalence_tensorLeft
  exact (tensorLeft X).map_preimage _

theorem monodromyIso_crossing (hx : IsTensorInvertible X) (U : C) :
    X ◁ (monodromyIso hx U).hom ≫ (β_ U X).inv = (β_ X U).hom := by
  rw [monodromyIso_spec]
  simp only [doubleBraiding, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Double braiding with an invertible object defines a monoidal natural
automorphism of the identity, characterized by `X ◁ s_U = β_{X,U} ≫ β_{U,X}`. -/
def ofInvertible (hx : IsTensorInvertible X) : TensorIdentityAut C := by
  letI := hx.isEquivalence_tensorLeft
  let e : 𝟭 C ≅ 𝟭 C := NatIso.ofComponents (monodromyIso hx) fun {U V} f => by
    apply (tensorLeft X).map_injective
    rw [Functor.map_comp, Functor.map_comp]
    change X ◁ f ≫ X ◁ (monodromyIso hx V).hom = X ◁ (monodromyIso hx U).hom ≫ X ◁ f
    rw [monodromyIso_spec, monodromyIso_spec, doubleBraiding_naturality_right]
  refine ⟨Aut.of e, show e.hom.IsMonoidal from ?_⟩
  constructor
  · change 𝟙 _ ≫ (monodromyIso hx (𝟙_ C)).hom = 𝟙 _
    rw [Category.id_comp]
    apply (tensorLeft X).map_injective
    rw [(tensorLeft X).map_id]
    exact (monodromyIso_spec hx _).trans (Centralizes.unit_left X).symm
  · intro U V
    change 𝟙 _ ≫ (monodromyIso hx (U ⊗ V)).hom =
      ((monodromyIso hx U).hom ⊗ₘ (monodromyIso hx V).hom) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply (tensorLeft X).map_injective
    apply (cancel_mono (β_ (U ⊗ V) X).inv).mp
    change X ◁ (monodromyIso hx (U ⊗ V)).hom ≫ _ =
      X ◁ ((monodromyIso hx U).hom ⊗ₘ (monodromyIso hx V).hom) ≫ _
    rw [monodromyIso_crossing, braiding_tensor_left_inv, cross_tensor,
      monodromyIso_crossing, monodromyIso_crossing, braiding_tensor_right_hom]

theorem ofInvertible_spec (hx : IsTensorInvertible X) (U : C) :
    X ◁ (ofInvertible hx).app U = (doubleBraiding X U).hom := monodromyIso_spec hx U

theorem ofInvertible_crossing (hx : IsTensorInvertible X) (U : C) :
    X ◁ (ofInvertible hx).app U ≫ (β_ U X).inv = (β_ X U).hom := monodromyIso_crossing hx U

/-- A central object has character `s` when its half-braiding differs
from the negative braiding by the component `s_U` on each test object. -/
def HasCharacter (s : TensorIdentityAut C) (A : Center C) : Prop :=
  ∀ U : C, A.1 ◁ s.app U ≫ (β_ U A.1).inv = (A.2.β U).hom

theorem centralUnit_hasCharacter (s : TensorIdentityAut C) : s.HasCharacter s.centralUnit :=
  fun U => (s.centralUnit_crossing U).symm

theorem ofInvertible_hasCharacter (hx : IsTensorInvertible X) :
    (ofInvertible hx).HasCharacter ((Center.ofBraided C).obj X) :=
  ofInvertible_crossing hx

variable {s t : TensorIdentityAut C} {A B : Center C}

/-- An isomorphism in the center preserves the character of a half-braiding. -/
theorem HasCharacter.of_iso (h : s.HasCharacter A) (e : A ≅ B) : s.HasCharacter B := by
  intro U
  let f : A.1 ≅ B.1 := (Center.forget C).mapIso e
  have nat : f.hom ▷ U ≫ (B.2.β U).hom = (A.2.β U).hom ≫ U ◁ f.hom := e.hom.comm U
  apply (cancel_epi (f.hom ▷ U)).mp
  rw [nat, ← whisker_exchange_assoc, braiding_inv_naturality_left, ← Category.assoc, h U]

/-- A character is unique if left tensoring by the underlying object is faithful. -/
theorem HasCharacter.unique (h : s.HasCharacter A) (h' : t.HasCharacter A)
    [(tensorLeft A.1).Faithful] : s = t := by
  apply ext
  intro U
  apply (tensorLeft A.1).map_injective
  exact (cancel_mono (β_ U A.1).inv).mp ((h U).trans (h' U).symm)

/-- Isomorphic central lifts of the tensor unit give equal automorphisms. -/
theorem centralUnit_iso_iff : Nonempty (s.centralUnit ≅ t.centralUnit) ↔ s = t := by
  refine ⟨fun ⟨e⟩ => ?_, by rintro rfl; exact ⟨Iso.refl _⟩⟩
  let := (show IsTensorInvertible t.centralUnit.1 from isTensorInvertible_unit).isEquivalence_tensorLeft
  exact (s.centralUnit_hasCharacter.of_iso e).unique t.centralUnit_hasCharacter

/-- Characters multiply under the tensor product in the center. -/
theorem HasCharacter.tensor (ha : s.HasCharacter A) (hb : t.HasCharacter B) :
    (s*t).HasCharacter (A ⊗ B) := by
  intro U
  rw [mul_comm, mul_app]
  simp only [Center.tensor_β, Center.tensor_fst, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [← ha U, ← hb U]
  calc
    _ = (α_ A.1 B.1 U).hom ≫
        A.1 ◁ (B.1 ◁ t.app U ≫ B.1 ◁ s.app U ≫ (β_ U B.1).inv) ≫
        (α_ A.1 U B.1).inv ≫ (β_ U A.1).inv ▷ B.1 ≫ (α_ U A.1 B.1).hom := by
      rw [braiding_tensor_right_inv]
      monoidal
    _ = _ := by rw [braiding_inv_naturality_right]; monoidal

/-- Monodromy descends to isomorphism classes of invertible objects. -/
theorem ofInvertible_congr {Y : C} (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y)
    (e : X ≅ Y) : ofInvertible hx = ofInvertible hy := by
  let := (show IsTensorInvertible ((Center.ofBraided C).obj Y).1 from hy).isEquivalence_tensorLeft
  exact ((ofInvertible_hasCharacter hx).of_iso ((Center.ofBraided C).mapIso e)).unique
    (ofInvertible_hasCharacter hy)

/-- For invertible `X,Y`, the automorphism of `X ⊗ Y` is the product
of the two monodromy automorphisms. -/
theorem ofInvertible_tensor {Y : C} (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y) :
    ofInvertible (hx.tensor hy) = ofInvertible hx * ofInvertible hy := by
  let F := Center.ofBraided C
  let := (show IsTensorInvertible (F.obj (X ⊗ Y)).1 from hx.tensor hy).isEquivalence_tensorLeft
  exact (ofInvertible_hasCharacter (hx.tensor hy)).unique
    (((ofInvertible_hasCharacter hx).tensor (ofInvertible_hasCharacter hy)).of_iso
      (Functor.Monoidal.μIso F X Y))

/-- An invertible object defines the identity automorphism exactly when
it lies in the Müger center. -/
theorem ofInvertible_eq_one_iff (hx : IsTensorInvertible X) :
    ofInvertible hx = 1 ↔ braidedCentralizer (⊤ : ObjectProperty C) X := by
  let := hx.isEquivalence_tensorLeft
  constructor
  · intro h U _
    rw [Centralizes, ← ofInvertible_spec hx, h, one_app, whiskerLeft_id]
  · intro h
    apply ext
    intro U
    apply (tensorLeft X).map_injective
    exact (ofInvertible_spec hx U).trans ((h U trivial).trans (whiskerLeft_id _ _).symm)

omit [BraidedCategory C] in
/-- A representative of a unit of the skeleton is tensor-invertible. -/
theorem invertibleRepresentative (u : (Skeleton C)ˣ) :
    IsTensorInvertible ((fromSkeleton C).obj u.val) := by
  rw [isTensorInvertible_iff_isUnit, toSkeleton_fromSkeleton_obj]
  exact u.isUnit

/-- The canonical monodromy homomorphism `Inv(C) → Aut⊗(𝟭 C)`. -/
def monodromyHom (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    (Skeleton C)ˣ →* TensorIdentityAut C :=
  MonoidHom.mk' (fun u => ofInvertible (invertibleRepresentative u)) fun u v => by
    rw [← ofInvertible_tensor]
    apply ofInvertible_congr
    apply Classical.choice
    apply toSkeleton_eq_toSkeleton_iff.mp
    rw [Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj,
      toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj, Units.val_mul]

/-- The monodromy homomorphism computes on any representative of the class. -/
theorem monodromyHom_apply (hx : IsTensorInvertible X) :
    monodromyHom C ((isTensorInvertible_iff_isUnit X).mp hx).unit = ofInvertible hx := by
  apply ofInvertible_congr
  apply Classical.choice
  apply toSkeleton_eq_toSkeleton_iff.mp
  exact toSkeleton_fromSkeleton_obj _

/-- Its kernel is exactly the group of invertible transparent objects. -/
theorem monodromyHom_eq_one_iff (u : (Skeleton C)ˣ) :
    monodromyHom C u = 1 ↔ braidedCentralizer (⊤ : ObjectProperty C) ((fromSkeleton C).obj u.val) :=
  ofInvertible_eq_one_iff (invertibleRepresentative u)

end CatLib.TensorIdentityAut
