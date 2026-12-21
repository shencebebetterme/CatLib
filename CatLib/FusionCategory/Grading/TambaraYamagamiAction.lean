/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:55:19 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.PointedDual
public import CatLib.FusionCategory.Grading.TambaraYamagamiKernel
public import CatLib.FusionCategory.Grading.TambaraYamagamiUnits
public import CatLib.FusionCategory.EssentialImage
public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification

/-! # The transparent subgroup acting on a modularized Tambara–Yamagami category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false

theorem FusionImage.reflect_simple (k : Type*) [Field k] [IsAlgClosed k] {A B : Type*} [Category* A] [Category* B] [FusionCategory k A]
    [FusionCategory k B] (E : A ⥤ B) [E.Additive] [E.Linear k] (ff : E.FullyFaithful)
    (X : A) [Simple (E.obj X)] : Simple X := by
  let d := LinearEquiv.ofBijective (E.mapLinearMap k (X := X) (Y := X)) (ff.map_bijective X X)
  exact (IsMultifusionCategory.semisimple (k := k) X).simple_of_end_finrank_one k
    (d.finrank_eq.trans (finrank_endomorphism_simple_eq_one k (E.obj X)))

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{0} C] [Category* D] [BraidedFusionCategory k C]
    [BraidedFusionCategory k D] [Fintype (SimpleClass C)] {G : Type} [Group G] [Fintype G]
    (h : HasTambaraYamagamiRules C) (ns : ¬ ∀ X Y : C, Centralizes X Y)

include h ns in
theorem HasTambaraYamagamiRules.acting_group (J : C ⥤ D) [J.Braided] [J.Additive] (dom : IsDominant J)
    (nd : IsMugerNondegenerate D) (F : FDRep k G ⥤ C) [F.Braided] [F.Additive]
    [F.Linear k] [F.Full] [F.Faithful] (c : ∀ V X, Centralizes X (F.obj V))
    (t : ∀ X, (∀ Y, Centralizes X Y) → F.essImage X) :
    IsMulCommutative G ∧ Nonempty (G ≃* (Units.map (Skeleton.monoidHom J)).ker) := by
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  let : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  have pt : IsPointedTensorCategory (C := FDRep k G) := by
    intro V s
    let := FusionImage.simple k F ff V
    have tr : IsTensorInvertible (F.obj V) := by
      by_contra non
      obtain ⟨i,ni,m⟩ := h.near_integral_over k
      obtain ⟨u⟩ := h.unique (F.obj V) i.rep inferInstance inferInstance non ni
      exact ns (m.exceptional_transparent_iff.mp
        (fun Y _ => ((c V Y).of_mono_right u.inv).symm))
    apply (simple_invertible_iff_fpDim_sq_one k V).mpr
    rw [← fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm]
    exact (simple_invertible_iff_fpDim_sq_one k _).mp tr
  obtain ⟨ab,⟨e⟩⟩ := FiniteGroupRepresentations.pointed_dual_over k G pt
  let f := Units.map (Skeleton.monoidHom F)
  have inj : Function.Injective f := by
    intro x y w
    obtain ⟨i⟩ := toSkeleton_eq_toSkeleton_iff.mp
      (show toSkeleton (F.obj ((fromSkeleton _).obj x.val)) =
        toSkeleton (F.obj ((fromSkeleton _).obj y.val)) from congrArg Units.val w)
    apply Units.ext
    simpa only [toSkeleton_fromSkeleton_obj] using
      toSkeleton_eq_toSkeleton_iff.mpr ⟨ff.preimageIso i⟩
  have eq : f.range = (Units.map (Skeleton.monoidHom J)).ker := by
    ext x
    rw [unit_kernel k J dom nd]
    constructor
    · rintro ⟨y,rfl⟩ Y
      let V := (fromSkeleton _).obj y.val
      exact ((c V Y).of_mono_right ((skeletonEquivalence C).counitIso.app (F.obj V)).hom).symm
    intro a
    let X := (fromSkeleton C).obj x.val
    obtain ⟨V,⟨i⟩⟩ := t X a
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    let : Simple X := (PointedBraiding.invertible x).simple
    let : Simple (F.obj V) := Simple.of_iso i
    let : Simple V := FusionImage.reflect_simple k F ff V
    refine ⟨((isTensorInvertible_iff_isUnit V).mp (pt V inferInstance)).unit,Units.ext ?_⟩
    exact (toSkeleton_eq_toSkeleton_iff.mpr
      ⟨F.mapIso ((skeletonEquivalence _).counitIso.app V) ≪≫ i⟩).trans
        (toSkeleton_fromSkeleton_obj x.val)
  rw [← eq]
  exact ⟨ab,⟨e.symm.trans (MonoidHom.ofInjective inj)⟩⟩

end CatLib
