/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:25:55 +08:00
-/
module

public import CatLib.FusionCategory.BraidedEquivalenceBicategory
public import CatLib.CategoryTheory.Monoidal.InvertibleObjects
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Extension.TensorAut
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-! # The categorical group of linear braided autoequivalences

The endomorphisms of a braided fusion category in the bicategory of
braided equivalences form a monoidal groupoid. Reversing the tensor order
makes its multiplication agree with the composition convention of
`BraidedAutEquivClass`. Its isotropy groups are canonically identified with
the tensor automorphisms of the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [BraidedFusionCategory k C]

/-- Linear braided autoequivalences and monoidal natural isomorphisms, with
`F ⊗ G` applying `G` first. -/
abbrev BraidedAut := (BraidedEquivalenceGroupoid k C C)ᴹᵒᵖ

namespace BraidedAut
open BraidedEquivalenceGroupoid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

instance : Groupoid (BraidedAut k C) :=
  Groupoid.ofFullyFaithfulToGroupoid (unmopEquiv (BraidedEquivalenceGroupoid k C C)).functor
    (Functor.FullyFaithful.ofFullyFaithful _)

instance : MonoidalCategory (BraidedAut k C) := by
  let A : BraidedFusionCat.{w, v, u} k := { carrier := C, isFusion := AdmitsFusion.ofExisting k C }
  letI : MonoidalCategory (BraidedEquivalenceGroupoid k C C) :=
    inferInstanceAs (MonoidalCategory (EndMonoidal A))
  exact inferInstanceAs (MonoidalCategory (BraidedEquivalenceGroupoid k C C)ᴹᵒᵖ)

variable {k C}

/-- Equip the underlying functor with its linear braided equivalence data. -/
def toLinear (F : BraidedAut k C) : LinearBraidedEquivalence k C C := by
  let J := F.unmop.of.obj.toFunctor
  have h := F.unmop.of.property
  have : IsIso (Functor.LaxMonoidal.ε J) := h.1.1
  have : ∀ X Y, IsIso (Functor.LaxMonoidal.μ J X Y) := h.1.2
  have : J.IsEquivalence := h.2.2.1
  exact {
    equiv := J.asEquivalence
    additive := h.2.1.choose
    linear := h.2.1.choose_spec
    braided := { toMonoidal := Functor.Monoidal.ofLaxMonoidal J, braided := h.2.2.2 } }

/-- Forget the choice of quasi-inverse of a linear braided autoequivalence. -/
def ofLinear (F : LinearBraidedEquivalence k C C) : BraidedAut k C :=
  mop ⟨⟨LaxMonoidalFunctor.of F.equiv.functor,
    ⟨⟨inferInstanceAs (IsIso (Functor.LaxMonoidal.ε F.equiv.functor)),
       fun X Y => inferInstanceAs (IsIso (Functor.LaxMonoidal.μ F.equiv.functor X Y))⟩,
      ⟨F.additive, F.linear⟩, inferInstanceAs F.equiv.functor.IsEquivalence,
      fun X Y => Functor.LaxBraided.braided (F := F.equiv.functor) X Y⟩⟩⟩

/-- The class of an object in the group of braided autoequivalences. -/
def cls (F : BraidedAut k C) : BraidedAutEquivClass k C := BraidedAutEquivClass.of (toLinear F)

@[simp] theorem cls_ofLinear (F : LinearBraidedEquivalence k C C) :
    cls (ofLinear F) = BraidedAutEquivClass.of F :=
  BraidedAutEquivClass.of_eq_iff.mpr
    ⟨Iso.refl _, inferInstanceAs (NatTrans.IsMonoidal (𝟙 F.equiv.functor))⟩

variable (k C) in
theorem cls_surjective : Function.Surjective (cls (k := k) (C := C)) := by
  intro a
  exact ⟨ofLinear (Quotient.out a), (cls_ofLinear _).trans (Quotient.out_eq a)⟩

/-- Two linear braided autoequivalences have the same class exactly when
there is a monoidal natural isomorphism between them. -/
theorem nonempty_hom_iff (F G : BraidedAut k C) : Nonempty (F ⟶ G) ↔ cls F = cls G := by
  rw [cls, cls, BraidedAutEquivClass.of_eq_iff]
  constructor
  · rintro ⟨η⟩
    exact ⟨asIso (natTrans η.unmop), η.unmop.iso.hom.hom.isMonoidal⟩
  · rintro ⟨e, he⟩
    exact ⟨(isoMk (F := F.unmop) (G := G.unmop) e he).hom.mop⟩

@[simp] theorem cls_tensor (F G : BraidedAut k C) : cls (F ⊗ G) = cls F * cls G := by
  rw [cls, cls, cls, BraidedAutEquivClass.of_mul]
  exact BraidedAutEquivClass.of_eq_iff.mpr ⟨Iso.refl _,
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 ((toLinear G).equiv.functor ⋙
      (toLinear F).equiv.functor)))⟩

variable (k C) in
@[simp] theorem cls_unit : cls (𝟙_ (BraidedAut k C)) = 1 :=
  BraidedAutEquivClass.of_eq_iff.mpr
    ⟨Iso.refl _, inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 C)))⟩

/-- Every object has a tensor inverse, supplied by the inverse class. -/
theorem isTensorInvertible (F : BraidedAut k C) : IsTensorInvertible F := by
  obtain ⟨G, h⟩ := cls_surjective k C (cls F)⁻¹
  obtain ⟨a⟩ := (nonempty_hom_iff (F ⊗ G) (𝟙_ _)).mpr (by simp [h])
  obtain ⟨b⟩ := (nonempty_hom_iff (G ⊗ F) (𝟙_ _)).mpr (by simp [h])
  exact ⟨G, ⟨asIso a⟩, ⟨asIso b⟩⟩

variable (k C) in
theorem isCategoricalGroup : IsCategoricalGroup (BraidedAut k C) :=
  ⟨inferInstance, isTensorInvertible⟩

variable (F : BraidedAut k C)

/-- Extend the components of an automorphism of `F` to the whole category. -/
def toIdentityAut (a : Aut F) : TensorIdentityAut C :=
  letI : (asIso (natTrans a.asIso.hom.unmop)).hom.IsMonoidal :=
    a.asIso.hom.unmop.iso.hom.hom.isMonoidal
  TensorIdentityAut.ofEquivalence (toLinear F).equiv (asIso (natTrans a.asIso.hom.unmop))

@[simp] theorem toIdentityAut_app (a : Aut F) (X : C) :
    (toIdentityAut F a).app ((toLinear F).equiv.functor.obj X) =
      (natTrans a.asIso.hom.unmop).app X := by
  unfold toIdentityAut
  rw [TensorIdentityAut.ofEquivalence_app]
  rfl

/-- Restrict an automorphism of the identity to the essential image of `F`. -/
def ofIdentityAut (s : TensorIdentityAut C) : Aut F := by
  let J := (toLinear F).equiv.functor
  let e := J.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft J s.val.asIso ≪≫ J.rightUnitor
  have he : e.hom.IsMonoidal := inferInstanceAs
    (J.rightUnitor.inv ≫ Functor.whiskerLeft J s.val.asIso.hom ≫ J.rightUnitor.hom).IsMonoidal
  exact Aut.of (asIso (isoMk (F := F.unmop) (G := F.unmop) e he).hom.mop)

@[simp] theorem ofIdentityAut_app (s : TensorIdentityAut C) (X : C) :
    (natTrans (ofIdentityAut F s).asIso.hom.unmop).app X =
      s.app ((toLinear F).equiv.functor.obj X) := by
  change 𝟙 _ ≫ s.app _ ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- Isotropy in the braided autoequivalence groupoid is the group of tensor
automorphisms of the identity. The identification is characterized on `F X`. -/
def autEquiv : Aut F ≃* TensorIdentityAut C where
  toFun := toIdentityAut F
  invFun := ofIdentityAut F
  left_inv a := by
    apply Aut.ext
    apply Iso.ext
    apply Quiver.Hom.unmop_inj
    apply BraidedEquivalenceGroupoid.hom_ext
    intro X
    rw [ofIdentityAut_app, toIdentityAut_app]
  right_inv s := TensorIdentityAut.ext_of_equivalence (toLinear F).equiv fun X => by
    rw [toIdentityAut_app, ofIdentityAut_app]
  map_mul' a b := TensorIdentityAut.ext_of_equivalence (toLinear F).equiv fun X => by
    rw [toIdentityAut_app, mul_comm (toIdentityAut F a), TensorIdentityAut.mul_app,
      toIdentityAut_app, toIdentityAut_app]
    rfl

end BraidedAut
end CatLib
