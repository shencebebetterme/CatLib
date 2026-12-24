/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:32:08 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeCentralizer
public import CatLib.TensorCategory.Braided.JoinDimension
public import CatLib.FusionCategory.Center.Subcategory

/-! # Images of tensor subcategories under the two sections of the center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C] {S : ObjectProperty C}
    (h : IsTensorSubcategory S)

abbrev positivePart {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
    (R : ObjectProperty A) : ObjectProperty (Center A) :=
  (R.ι ⋙ Center.ofBraided A).essImage

abbrev negativePart (A : Type*) [Category* A] [MonoidalCategory A] [BraidedCategory A] :
    ObjectProperty (Center A) := (reverseBraided (A := A)).essImage

local instance add {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
    [Preadditive A] [MonoidalPreadditive A] : (Center.ofBraided A).Additive where
  map_add := by intros; exact Center.ext _ _ rfl

include h in
theorem positivePart_tensor : IsTensorSubcategory (positivePart S) := by
  let := CentralEnd.finiteTensor k C
  let := h.isMonoidal
  let := h.finiteTensorCategory k
  let := h.isTensorFunctor_inclusion k
  let := section_tensor k C
  let : (Center.ofBraided C).Full := centerOfBraidedFullyFaithful.full
  let := IsTensorFunctor.compose k S.ι (Center.ofBraided C)
  exact TensorFunctor.image_subcategory k _

theorem positivePart_dim :
    letI := CentralEnd.finiteTensor k C
    (positivePart_tensor k h).fpDimension k = h.fpDimension k := by
  let := CentralEnd.finiteTensor k C
  let := h.isMonoidal
  let := h.finiteTensorCategory k
  let := h.isTensorFunctor_inclusion k
  let := section_tensor k C
  let : (Center.ofBraided C).Full := centerOfBraidedFullyFaithful.full
  let := IsTensorFunctor.compose k S.ι (Center.ofBraided C)
  exact (positivePart_tensor k h).dimension_of_image k (S.ι ⋙ Center.ofBraided C) rfl

theorem negativePart_tensor (C : Type (u+1)) [Category.{u} C] [FiniteTensorCategory k C]
    [BraidedCategory C] : IsTensorSubcategory (negativePart C) := by
  let := CentralEnd.finiteTensor k C
  let : (reverseBraided (A := C)).Full := (@centerOfBraidedFullyFaithful C _ _ (reverseBraiding C)).full
  let : IsTensorFunctor k (reverseBraided (A := C)) := @section_tensor k _ C _ _ (reverseBraiding C)
  exact TensorFunctor.image_subcategory k (reverseBraided (A := C))

theorem negativePart_dim (C : Type (u+1)) [Category.{u} C] [FiniteTensorCategory k C]
    [BraidedCategory C] :
    letI := CentralEnd.finiteTensor k C
    (negativePart_tensor k C).fpDimension k = globalFPDim k C := by
  let := CentralEnd.finiteTensor k C
  let : (reverseBraided (A := C)).Full := (@centerOfBraidedFullyFaithful C _ _ (reverseBraiding C)).full
  let : IsTensorFunctor k (reverseBraided (A := C)) := @section_tensor k _ C _ _ (reverseBraiding C)
  exact (negativePart_tensor k C).dimension_of_image k (reverseBraided (A := C)) rfl

omit [IsAlgClosed k] in
theorem section_intersection (S : ObjectProperty C) :
    positivePart S ⊓ negativePart C = positivePart (S ⊓ braidedCentralizer ⊤) := by
  funext Z
  apply propext
  constructor
  · rintro ⟨⟨X,⟨e⟩⟩,Y,⟨f⟩⟩
    exact ⟨⟨X.obj,X.property,fun V _ => transparent_of_braidedLift_iso (e ≪≫ f.symm) V⟩,⟨e⟩⟩
  · rintro ⟨X,⟨e⟩⟩
    let between : (Center.ofBraided C).obj X.obj ≅ (reverseBraided (A := C)).obj X.obj :=
      (RelativeCenter.equivIdentity C).fullyFaithfulFunctor.preimageIso
        (RelativeCenter.sectionIso (𝟭 C) X.obj (fun V => X.property.2 V trivial))
    exact ⟨⟨⟨X.obj,X.property.1⟩,⟨e⟩⟩,X.obj,⟨between.symm ≪≫ e⟩⟩

include h in
/-- The centralizer of the join of the lifted subcategory and the
negative section is the positive lift of the original centralizer. -/
theorem section_join_centralizer :
    braidedCentralizer (tensorJoin (positivePart S) (negativePart C)) =
      positivePart (braidedCentralizer S) := by
  let := CentralEnd.finiteTensor k C
  let a := positivePart_tensor k h
  let b := negativePart_tensor k C
  let d := positivePart_tensor k (RelativeCenter.centralizer_tensor k h)
  apply le_antisymm
  · intro Z z
    have e (U : C) : (Z.2.β U).hom = (β_ Z.1 U).hom :=
      (centralizes_negative_iff Z U).mp
        (z _ (IsTensorSubcategory.le_join_right k a _ ⟨U,⟨Iso.refl _⟩⟩))
    have c : braidedCentralizer S Z.1 := by
      intro X x
      have t := (centralizes_positive_iff Z X).mp
        (z _ (IsTensorSubcategory.le_join_left k b _ ⟨⟨X,x⟩,⟨Iso.refl _⟩⟩))
      exact (centralizes_iff_braiding _ _).mpr ((e X).symm.trans t)
    refine ⟨⟨Z.1,c⟩,⟨Center.isoMk ⟨𝟙 _,fun U => ?_⟩⟩⟩
    rw [id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
    exact e U
  apply (le_braidedCentralizer_iff ..).mpr
  apply IsTensorSubcategory.join_le k (RelativeCenter.centralizer_tensor k d)
  · rintro _ ⟨X,⟨e⟩⟩ _ ⟨Y,⟨f⟩⟩
    have q : Centralizes ((Center.ofBraided C).obj Y.obj) ((Center.ofBraided C).obj X.obj) :=
      (centralizes_positive_iff _ _).mpr
        ((centralizes_iff_braiding _ _).mp (Y.property X.obj X.property))
    exact ((q.of_mono_right e.inv).symm.of_mono_right f.inv)
  · rintro _ ⟨X,⟨e⟩⟩ _ ⟨Y,⟨f⟩⟩
    have q : Centralizes ((Center.ofBraided C).obj Y.obj) ((reverseBraided (A := C)).obj X) :=
      (centralizes_negative_iff _ _).mpr rfl
    exact ((q.of_mono_right e.inv).symm.of_mono_right f.inv)

end CatLib.FusionCenter
