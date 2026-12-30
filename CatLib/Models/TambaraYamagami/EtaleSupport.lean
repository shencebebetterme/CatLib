/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:49:54 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.PositiveTwist
public import CatLib.Models.TambaraYamagami.Centralizer
public import CatLib.FusionCategory.Grading.TambaraYamagamiCondensation

/-! # Connected étale support and transparency in Tambara–Yamagami categories

In every nonsymmetric realization, a connected étale algebra is
transparent precisely when its support avoids the duality object.
A nontransparent algebra has pointed ordinary and local module
categories. Its multiplicity on the duality object is determined by
the order of its group support.
-/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.CatalogRow
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {n : ℕ} {t : FusionTable n} {u d} {h : t.Laws u d}
    (R : CatalogRow A h) (P : BraidedRealization ℂ h)
    {B : P.C} [MonObj B] (ha : IsConnectedEtaleAlgebraObject ℂ B)
local notation "e" => R.numbering P.toRealization
local notation "Q" => R.basis P.toRealization
local notation "Z" => braidedCentralizer (⊤ : ObjectProperty P.C)

include ha in
theorem etale_transparent_iff :
    (Z) B ↔ (∀ f : ((e) .duality).rep ⟶ B, f = 0) ∨
      ∀ X Y : P.C, Centralizes X Y := by
  constructor
  · intro hz
    by_cases w : ∀ f : ((e) .duality).rep ⟶ B, f = 0
    · exact .inl w
    obtain ⟨f,hf⟩ := not_forall.mp w
    right
    rw [(Q).symmetric_iff,← (Q).duality_transparent_iff,R.objects]
    exact fun Y _ =>
      ((centralizes_iff_forall_occurring ℂ).mp (hz Y trivial).symm _ f hf).symm
  · rintro (z|s) X _
    · apply Centralizes.symm
      apply (centralizes_iff_forall_occurring ℂ).mpr
      intro i
      obtain ⟨a,rfl⟩ := (e).surjective i
      intro f hf
      cases a with
      | duality => exact (hf (z f)).elim
      | grp a =>
        have q := ((Q).group_transparent_iff a).mpr (R.etale_group P ha a f hf)
        rw [R.objects] at q
        exact (q X trivial).symm
    · exact s _ _

include ha in
/-- Away from the distinguished Gauss root all connected étale
algebras lie in the group sector and have only local modules. -/
theorem transparent_of_root_ne (ne : (Q).parameter.α ≠
    (Real.sqrt (Fintype.card A) : ℂ) * (Q).τ) :
    pointedSubcategory B ∧ (Z) B ∧ ∀ M : RightModules B, IsLocalModule B M := by
  have z : ∀ f : ((e) .duality).rep ⟶ B, f = 0 :=
    fun f => by_contra fun hf => ne (R.etale_duality P ha f hf)
  have tr := (R.etale_transparent_iff P ha).mpr (.inl z)
  exact ⟨pointed_of_no_duality ℂ (e) (R.multiplicity _) _ z,tr,fun M =>
    isLocalModule_of_centralizes _ (tr M.A trivial).symm⟩

variable (size : 1 < Fintype.card A)

include ha size in
theorem etale_nontransparent (nt : ¬ (Z) B) :
    ¬ pointedSubcategory B ∧ (Q).parameter.α = (Real.sqrt (Fintype.card A) : ℂ) * (Q).τ := by
  have nz : ¬ ∀ f : ((e) .duality).rep ⟶ B, f = 0 :=
    fun z => nt ((R.etale_transparent_iff P ha).mpr (.inl z))
  obtain ⟨f,hf⟩ := not_forall.mp nz
  refine ⟨?_,R.etale_duality P ha f hf⟩
  let := SimpleClass.fintype ℂ P.C
  rw [← ClosedSimpleClasses.invertibles_property ℂ P.C]
  intro p
  exact duality_not_invertible ℂ (e) (R.multiplicity _) size (p _ ⟨f,hf⟩)

include ha size in
theorem duality_multiplicity (odd : ¬ pointedSubcategory B) :
    (Module.finrank ℂ (((e) .duality).rep ⟶ B) : ℝ) * Real.sqrt (Fintype.card A) =
      Nat.card ha.invertibleSupport := by
  let := SimpleClass.fintype ℂ P.C
  let i : {j : SimpleClass P.C // ¬ IsTensorInvertible j.rep} :=
    ⟨(e) .duality,duality_not_invertible ℂ (e) (R.multiplicity _) size⟩
  have uniq : ∀ j : {j : SimpleClass P.C // ¬ IsTensorInvertible j.rep}, j = i := by
    intro j
    exact Subtype.ext (SimpleClass.eq_of_nonempty_rep_iso
      (noninvertible_label ℂ (e) (R.multiplicity _) j.property))
  have q := (rules_of_labels ℂ (e) (R.multiplicity _) size).odd_mass ha odd
  rw [Finset.sum_eq_single i (fun j _ hj => (hj (uniq j)).elim)
    (fun m => (m (Finset.mem_univ i)).elim)] at q
  change (Module.finrank ℂ (((e) .duality).rep ⟶ B) : ℝ) *
    fusionFPDim ℂ ((e) .duality).rep = _ at q
  rwa [R.numbering_fpDim,dimension_duality] at q

include ha R size in
theorem pointed_of_nontransparent (nt : ¬ (Z) B) :
    letI := ha.1.1
    IsPointedTensorCategory (C := RightModules B) ∧
      IsPointedTensorCategory (C := LocalModules B) := by
  let := ha.1.1
  have odd := (R.etale_nontransparent P ha size nt).1
  have r := rules_of_labels ℂ (e) (R.multiplicity _) size
  exact ⟨(r.pointed_modules_of_odd_support ha odd).1,r.pointed_local_of_odd_support ha odd⟩

end CatLib.TambaraYamagami.CatalogRow
