/-
Copyright (c) 2026 shence.
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-27 14:20:44 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.Invertible
public import CatLib.TensorCategory.ProjectiveSocle
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # The two conventions for the distinguished invertible object

The socle of the unit cover is dual to EGNO's distinguished object, the
simple top of the dual unit cover. In particular the two choices give the
same conjugation formula once the direction of duality is specified.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]

include k in
/-- The two simple subobjects needed in the exterior product. -/
theorem HopfBimodule.unitCover_socles {P R : C} {p : P ⟶ 𝟙_ C} {q : (Pᘁ : C) ⟶ R} [Simple R]
    (hp : IsProjectiveCover p) (hq : IsProjectiveCover q) :
    (∃ i : (Rᘁ : C) ⟶ P, Mono i) ∧ (∃ j : 𝟙_ C ⟶ (Pᘁ : C), Mono j) := by
  have := hp.epi
  have := hq.epi
  have hR : IsDistinguishedObject R := ⟨inferInstance, P, p, q, hp, hq⟩
  have sp : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have sq : (ShortComplex.mk _ _ (kernel.condition q)).ShortExact :=
    { exact := ShortComplex.exact_kernel q }
  have : Mono (pᘁ) := (rightDual_shortExact k _ sp).mono_f
  have : Mono (ᘁq) := (leftDual_shortExact k _ sq).mono_f
  let a := (hR.isTensorInvertible k).dualIso (ᘁR : C) (Rᘁ : C)
  let b := leftDualIso (LeftRigidCategory.leftDual (Pᘁ : C)).exact
    (RightRigidCategory.rightDual P).exact
  let u := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  exact ⟨⟨a.inv ≫ (ᘁq) ≫ b.hom, inferInstance⟩, ⟨u.inv ≫ pᘁ, inferInstance⟩⟩

/-- The socle property in terms of monomorphisms, with no chosen
subobject representative. -/
theorem isSocle_mk_iff {A : Type*} [Category* A] [Abelian A] {P D : A}
    (i : D ⟶ P) [Mono i] :
    IsSocle (Subobject.mk i) ↔
      (∀ (S : A) (j : S ⟶ P), Simple S → Mono j → ∃ f : S ⟶ D, f ≫ i = j) ∧
      ∀ (T : A) (t : T ⟶ P), Mono t →
        (∀ (S : A) (j : S ⟶ P), Simple S → Mono j → ∃ f : S ⟶ T, f ≫ t = j) →
        ∃ f : D ⟶ T, f ≫ t = i := by
  constructor
  · refine fun h => ⟨fun S j _ _ => ?_, fun T t _ u => ?_⟩
    · have le : Subobject.mk j ≤ Subobject.mk i :=
        h.1 (show Simple (Subobject.mk j : A) from Simple.of_iso (Subobject.underlyingIso j))
      exact ⟨Subobject.ofMkLEMk _ _ le, Subobject.ofMkLEMk_comp le⟩
    · have le : Subobject.mk i ≤ Subobject.mk t := h.2 fun B hb => by
        obtain ⟨g, hg⟩ := u _ B.arrow hb inferInstance
        exact Subobject.le_mk_of_comm g hg
      exact ⟨Subobject.ofMkLEMk _ _ le, Subobject.ofMkLEMk_comp le⟩
  · rintro ⟨h, u⟩
    refine ⟨fun B hb => ?_, fun T ht => ?_⟩
    · obtain ⟨g, hg⟩ := h _ B.arrow hb inferInstance
      exact Subobject.le_mk_of_comm g hg
    · obtain ⟨g, hg⟩ := u _ T.arrow inferInstance fun S j _ _ => by
        have le : Subobject.mk j ≤ T :=
          ht (show Simple (Subobject.mk j : A) from Simple.of_iso (Subobject.underlyingIso j))
        exact ⟨Subobject.ofMkLE _ _ le, Subobject.ofMkLE_arrow le⟩
      exact Subobject.mk_le_of_comm g hg

/-- The socle convention for the distinguished object. -/
def IsUnitCoverSocle {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] (D : C) : Prop :=
  ∃ (P : C) (p : P ⟶ 𝟙_ C), IsProjectiveCover p ∧
    ∃ S : Subobject P, IsSocle S ∧ Nonempty (D ≅ (S : C))

variable {D E R : C}

include k in
/-- In every unit cover, the socle is the dual of the distinguished object. -/
theorem IsDistinguishedObject.unitCoverSocleIso (hR : IsDistinguishedObject R)
    {P : C} {p : P ⟶ 𝟙_ C} (hp : IsProjectiveCover p) {S : Subobject P}
    (hs : IsSocle S) : Nonempty ((S : C) ≅ (Rᘁ : C)) := by
  have := RingCategory.simpleUnit (C := C) k
  have := ((hR.isTensorInvertible k).dual (Rᘁ : C)).simple
  obtain ⟨sR, P', p', q, hp', hq⟩ := hR
  obtain ⟨e⟩ := hp'.nonempty_iso k hp
  obtain ⟨⟨i, hi⟩, _⟩ := HopfBimodule.unitCover_socles (k := k) hp' hq
  have := hp.projective
  have fin := LocallyFinite.finite_length (k := k) P
  have ind := hp.indecomposable k
  obtain ⟨T, ht, st⟩ := simple_socle_of_projective fin ind
  obtain rfl := hs.unique ht
  let j := i ≫ e.hom
  have sj : Simple (Subobject.mk j : C) := Simple.of_iso (Subobject.underlyingIso j)
  obtain rfl := (existsUnique_simple_subobject_of_projective fin ind).unique st sj
  exact ⟨Subobject.underlyingIso j⟩

include k in
/-- Every representative of the dual class occurs as a unit-cover socle. -/
theorem IsDistinguishedObject.unitCoverSocle_iff (hR : IsDistinguishedObject R) :
    IsUnitCoverSocle D ↔ Nonempty (D ≅ (Rᘁ : C)) := by
  constructor
  · rintro ⟨P, p, hp, S, hs, ⟨e⟩⟩
    obtain ⟨f⟩ := hR.unitCoverSocleIso k hp hs
    exact ⟨e ≪≫ f⟩
  · rintro ⟨e⟩
    obtain ⟨P, p, _, hp, _⟩ := hR.2
    have := RingCategory.simpleUnit (C := C) k
    have := hp.projective
    obtain ⟨S, hs, _⟩ := simple_socle_of_projective
      (LocallyFinite.finite_length (k := k) P) (hp.indecomposable k)
    obtain ⟨f⟩ := hR.unitCoverSocleIso k hp hs
    exact ⟨P, p, hp, S, hs, ⟨e ≪≫ f.symm⟩⟩

include k in
theorem exists_unitCoverSocle (C : Type*) [Category* C] [FiniteTensorCategory k C] :
    ∃ D : C, IsUnitCoverSocle D := by
  obtain ⟨R, hR⟩ := exists_distinguishedObject k C
  exact ⟨Rᘁ, (hR.unitCoverSocle_iff k).mpr ⟨Iso.refl _⟩⟩

namespace IsUnitCoverSocle
variable (hD : IsUnitCoverSocle D)
include k hD

theorem isTensorInvertible : IsTensorInvertible D := by
  obtain ⟨R, hR⟩ := exists_distinguishedObject k C
  obtain ⟨e⟩ := (hR.unitCoverSocle_iff k).mp hD
  exact ((hR.isTensorInvertible k).dual (Rᘁ : C)).of_iso e.symm

theorem simple : Simple D := by
  have := RingCategory.simpleUnit (C := C) k
  exact (hD.isTensorInvertible k).simple

theorem nonempty_iso (hE : IsUnitCoverSocle E) : Nonempty (D ≅ E) := by
  obtain ⟨R, hR⟩ := exists_distinguishedObject k C
  obtain ⟨e⟩ := (hR.unitCoverSocle_iff k).mp hD
  obtain ⟨f⟩ := (hR.unitCoverSocle_iff k).mp hE
  exact ⟨e ≪≫ f.symm⟩

theorem leftDualIso (hR : IsDistinguishedObject R) (E : C) [ExactPairing E D] :
    Nonempty (R ≅ E) := by
  obtain ⟨e⟩ := (hR.unitCoverSocle_iff k).mp hD
  exact ⟨CategoryTheory.leftDualIso (exactPairingCongrRight (X := R) e) inferInstance⟩

end IsUnitCoverSocle
end CatLib
