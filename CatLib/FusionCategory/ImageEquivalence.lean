/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:25:00 +08:00
-/
module

public import CatLib.FusionCategory.EssentialImage
public import CatLib.CategoryTheory.FullImageLift
public import CatLib.TensorCategory.Functor.Equivalence.Laws
import CatLib.CategoryTheory.Semisimple.EssentialImage

/-! # Identifying a fusion factor by its simple objects

A fully faithful linear tensor functor with the prescribed images of simples
identifies its source with the fusion subcategory they support. The
corestriction retains the functor's monoidal and braided structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionImage
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

variable (k : Type*) [Field k] [IsAlgClosed k] {A C : Type*} [Category* A] [Category* C]
    [FusionCategory k A] [FusionCategory k C]
    (F : A ⥤ C) [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    (S : ClosedSimpleClasses k C) (h : ∀ X, S.property X ↔ F.essImage X)

omit [F.Linear k] in
include ff in
/-- Matching the simple representatives suffices to determine the full image. -/
theorem property_of_labels [F.Monoidal] {I : Type*}
    (e : I ≃ SimpleClass A) (f : I ≃ SimpleClass S.Category)
    (p : ∀ i, Nonempty (F.obj (e i).rep ≅ (S.simpleEquiv (f i)).val.rep))
    (X : C) : S.property X ↔ F.essImage X := by
  let := ff.faithful
  have eq : S = classes k F ff := by
    apply le_antisymm
    · intro j hj
      obtain ⟨i,hi⟩ := (f.trans S.simpleEquiv).surjective ⟨j,hj⟩
      have a : (S.simpleEquiv (f i)).val = j := congrArg Subtype.val hi
      exact ⟨(e i).rep,⟨(p i).some ≪≫ eqToIso (congrArg SimpleClass.rep a)⟩⟩
    · rintro j ⟨Y,⟨q⟩⟩
      let := Simple.of_iso q
      let := simple_of_faithful_obj F Y
      obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of Y)
      have u : (e i).rep ≅ Y :=
        eqToIso (congrArg SimpleClass.rep hi) ≪≫ SimpleClass.repOfIso Y
      have a : (S.simpleEquiv (f i)).val = j :=
        SimpleClass.eq_of_iso ((p i).some.symm ≪≫ F.mapIso u ≪≫ q)
      exact a ▸ (S.simpleEquiv (f i)).property
  rw [eq,property]

/-- The given functor with its codomain restricted to the full image. -/
def through : A ⥤ S.Category :=
  S.property.lift F (fun X => (h _).mpr (F.obj_mem_essImage X))

local notation "m" => (fun X => Iff.mpr (h (Functor.obj F X)) (Functor.obj_mem_essImage F X))

instance throughAdditive : (through k F S h).Additive :=
  inferInstanceAs (S.property.lift F m).Additive

instance throughLinear : (through k F S h).Linear k :=
  S.property.lift_linear F m k

def throughFullyFaithful : (through k F S h).FullyFaithful :=
  S.property.fullyFaithfulLift F m ff

instance throughEssSurj : (through k F S h).EssSurj :=
  (S.property.lift_essSurj_iff F m).mpr fun Y => (h Y).mp

include ff in
omit [IsAlgClosed k] [FusionCategory k A] [F.Additive] [Functor.Linear k F] in
theorem throughEquivalence : (through k F S h).IsEquivalence :=
  (S.property.lift_isEquivalence_iff F m ff).mpr fun Y => (h Y).mp

/-- The actual equivalence onto the prescribed image subcategory. -/
def equivalence : A ≌ S.Category :=
  S.property.liftEquivalence F m ff (fun Y => (h Y).mp)

local notation "E" => equivalence k F ff S h

instance : (E).functor.Additive := throughAdditive k F S h

instance : (E).functor.Linear k := throughLinear k F S h

variable [Fintype (SimpleClass C)]

instance throughMonoidal [F.Monoidal] : (through k F S h).Monoidal :=
  monoidalLift S.property F m

instance throughBraided [BraidedCategory A] [BraidedCategory C] [F.Braided] :
    (through k F S h).Braided :=
  S.property.braidedLift F m

instance [F.Monoidal] : (E).functor.Monoidal := throughMonoidal k F S h

instance [BraidedCategory A] [BraidedCategory C] [F.Braided] : (E).functor.Braided :=
  throughBraided k F S h

include ff h in
omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem tensorEquivalent [F.Monoidal] : TensorCategory.IsTensorEquivalent k A S.Category :=
  (TensorCategory.isTensorEquivalent_iff k _ _).mpr
    ⟨E,inferInstance,inferInstance,inferInstance⟩

include ff h in
omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem braidedEquivalent [BraidedCategory A] [BraidedCategory C] [F.Braided] :
    TensorCategory.IsBraidedEquivalent k A S.Category :=
  (TensorCategory.isBraidedEquivalent_iff k _ _).mpr
    ⟨E,inferInstance,inferInstance,inferInstance⟩

end CatLib.FusionImage
