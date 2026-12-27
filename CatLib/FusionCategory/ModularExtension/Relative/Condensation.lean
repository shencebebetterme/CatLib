/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.BraidedEquivalence.Over
public import CatLib.FusionCategory.ModularExtension.Laws
public import CatLib.FusionCategory.ModularExtension.Relative.FreeOn

@[expose] public section
/-! # Condensation of an algebra -/

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory MonoidalCategory Limits MonObj CatLib.TensorCategory CatLib.LocalModules

namespace CatLib.FusionCategory.RelativeProduct
set_option backward.isDefEq.respectTransparency false

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {Z : Type u₂} [Category.{v₂} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The category `Z` with the functor `j : D ⥤ Z` is obtained from `P` by condensing the algebra
`A`: a linear braided equivalence of `Z` with the category of local `A`-modules takes `j` to the
functor of the free modules on the values of `t : D ⥤ P`. -/
def IsCondensation (t : D ⥤ P) [t.LaxMonoidal] (A : P) [MonObj A] [IsCommMonObj A] (j : D ⥤ Z)
    [j.LaxMonoidal] : Prop :=
  ∃ (H : Z ⥤ LocalModules A) (_ : H.Braided), H.IsEquivalence ∧ H.Additive ∧ H.Linear ℂ ∧
    IsFreeOn t A (j ⋙ H)

namespace IsCondensation

variable {t : D ⥤ P} [t.LaxMonoidal] {A : P} [MonObj A] [IsCommMonObj A] {j : D ⥤ Z}
  [j.LaxMonoidal]

/-- A condensation, along an isomorphism of the functor `t`. -/
theorem of_iso (h : IsCondensation t A j) {t' : D ⥤ P} [t'.LaxMonoidal] (g : t' ≅ t)
    [NatTrans.IsMonoidal g.hom] : IsCondensation t' A j := by
  obtain ⟨H, _, h1, h2, h3, h4⟩ := h
  exact ⟨H, _, h1, h2, h3, h4.of_iso_left g⟩

open scoped Obj in
/-- A condensation, along a linear braided equivalence. -/
theorem map {P' : Type u₃} [Category.{v₃} P'] [Preadditive P'] [Linear ℂ P'] [MonoidalCategory P']
    [BraidedCategory P'] [MonoidalPreadditive P'] [MonoidalLinear ℂ P'] [HasCoequalizers P']
    [∀ X : P', PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P', PreservesColimitsOfSize.{0, 0} (tensorRight X)] (h : IsCondensation t A j)
    (hA : IsSeparableAlgebraObject A) (F : P ⥤ P') [F.Braided] [F.IsEquivalence] [F.Additive]
    [F.Linear ℂ] : IsCondensation (t ⋙ F) (F.obj A) j := by
  obtain ⟨H, _, _, _, _, h⟩ := h
  let _ := mapBraided F hA
  exact ⟨H ⋙ CatLib.LocalModules.map F A, inferInstance, inferInstance, inferInstance,
    inferInstance, (h.map hA F).of_iso_right (Functor.associator j H _)⟩

/-- A condensation, along an isomorphism of algebras. -/
theorem of_isIso (h : IsCondensation t A j) {A' : P} [MonObj A'] [IsCommMonObj A'] (f : A' ⟶ A)
    [IsMonHom f] [IsIso f] : IsCondensation t A' j := by
  obtain ⟨H, _, _, _, _, h⟩ := h
  let _ := restrictScalarsBraided f
  exact ⟨H ⋙ restrictScalars f, inferInstance, inferInstance, inferInstance,
    inferInstance, (h.restrictScalars f).of_iso_right (Functor.associator j H _)⟩

section Stage

variable [HasCoequalizers (LocalModules A)]
  [∀ X : LocalModules A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : LocalModules A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open scoped Obj

/-- **Condensation in stages.**  Let `Z` be obtained by condensing an algebra `B` in the category of
local modules over `A`.  Then it is obtained by condensing the underlying algebra of `B`. -/
theorem stage {s : D ⥤ LocalModules A} [s.LaxMonoidal] {B : LocalModules A} [MonObj B] [IsCommMonObj B]
    (h : IsCondensation s B j) (ht : IsFreeOn t A s) : IsCondensation t ((forget A).obj B) j := by
  obtain ⟨H, _, _, _, _, h⟩ := h
  let _ := flattenBraided A (CommMon.mk B)
  let _ := flattenLocal_isEquivalence A (CommMon.mk B)
  let _ := flattenLocal_additive A (CommMon.mk B)
  let _ := flattenLocal_linear A (CommMon.mk B) ℂ
  exact ⟨H ⋙ flattenLocal A (CommMon.mk B), inferInstance, inferInstance, inferInstance,
    inferInstance, (ht.stage h).of_iso_right (Functor.associator j H _)⟩

end Stage

/-- **Condensation is unique.**  Two categories that are obtained by condensing the same algebra are
equivalent extensions. -/
theorem isEquivalentExtension {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    [BraidedCategory D] {t : D ⥤ P} [t.LaxMonoidal] {j : D ⥤ Z} [j.Braided]
    (h : IsCondensation t A j) {Z' : Type u₃} [Category.{v₃} Z'] [Preadditive Z'] [Linear ℂ Z']
    [MonoidalCategory Z'] [BraidedCategory Z'] {j' : D ⥤ Z'} [j'.Braided]
    (h' : IsCondensation t A j') : LinearBraidedEquivalence.Over ℂ j j' := by
  obtain ⟨H, _, _, _, _, h⟩ := h
  obtain ⟨H', _, _, _, _, h'⟩ := h'
  obtain ⟨φ, hφ⟩ := h.exists_iso h'
  exact ((LinearBraidedEquivalence.Over.comp_equivalence j H).trans (.of_iso φ)).trans
    (LinearBraidedEquivalence.Over.comp_equivalence j' H').symm

end IsCondensation

end CatLib.FusionCategory.RelativeProduct
