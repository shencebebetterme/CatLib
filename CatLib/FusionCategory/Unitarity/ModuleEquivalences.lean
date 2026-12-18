/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:04:05 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.ModuleIteration
public import CatLib.FusionCategory.Unitarity.Normalization

/-! # Unitarity of module equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe v
variable {C M N : Type*} [Category.{v} C] [Category.{v} M] [Category.{v} N]
  [UnitaryFusionCategory C]
  [Abelian M] [Linear ℂ M]
  [Abelian N] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
variable [CStarCategory M] [CStarCategory N] [DaggerAction C M] [DaggerAction C N]
  {F : M ⥤ N}

open DaggerAction

variable (h : PreservesDagger F)
include h

omit [DaggerAction C N] [MonoidalLeftAction C N] in
theorem boundary_normal (a : Aut (𝟭 M)) (X : C) (m : M) :
    letI := CStarCategory.endAlgebra (F.obj (X ⊙ₗ m))
    Commute (boundary F X m a) (star (boundary F X m a)) := by
  let t := X ⊴ₗ a.asIso.hom.app m
  have ht : t ≫ dagger t = dagger t ≫ t := by
    have p : a.asIso.hom.app m ≫ dagger (a.asIso.hom.app m) =
        dagger (a.asIso.hom.app m) ≫ a.asIso.hom.app m :=
      (a.asIso.hom.naturality (X := m) (Y := m) (dagger (a.asIso.hom.app m))).symm
    unfold t
    rw [acted,← actionHomRight_comp,← actionHomRight_comp,p]
  let u := t ≫ a.asIso.inv.app (X ⊙ₗ m)
  apply End.ext
  change dagger (F.map u) ≫ F.map u = F.map u ≫ dagger (F.map u)
  rw [← h,← F.map_comp,← F.map_comp]
  exact congrArg F.map (normal_comp a.asIso t ht).symm

theorem boundary_commute [F.IsEquivalence] (L : F.LeftLinear C) (a : Aut (𝟭 M)) (X : C) (m : M) :
    Commute (boundary F X m a) (defect L X m) := by
  have n (f : m ⟶ m) :
      F.map (X ⊴ₗ f) ≫ dagger (line L X m) = dagger (line L X m) ≫ X ⊴ₗ F.map f := by
    have e := congrArg dagger (line_nat L X (dagger f))
    rw [← acted,h,h] at e
    simpa only [DaggerCategory.dagger_comp,acted,DaggerCategory.dagger_dagger] using e.symm
  let b := a.asIso.inv.app (X ⊙ₗ m)
  have c (f : F.obj (X ⊙ₗ m) ⟶ F.obj (X ⊙ₗ m)) : f ≫ F.map b = F.map b ≫ f := by
    have e := congrArg F.map (a.asIso.inv.naturality (F.preimage f))
    simpa only [Functor.id_map,F.map_comp,F.map_preimage] using e
  apply End.ext
  change (dagger (line L X m) ≫ line L X m) ≫ F.map (X ⊴ₗ a.asIso.hom.app m ≫ b) =
    F.map (X ⊴ₗ a.asIso.hom.app m ≫ b) ≫ dagger (line L X m) ≫ line L X m
  rw [F.map_comp,Category.assoc (F.map _),← c (dagger _ ≫ _),Category.assoc (dagger _),
    Category.assoc (dagger _),reassoc_of% n]
  erw [reassoc_of% (line_nat L X (a.asIso.hom.app m))]

variable [FiniteAbelianCategory ℂ M] [FiniteAbelianCategory ℂ N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
  (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)
include sM sN

theorem normalize [F.IsEquivalence] [F.Additive] [F.Linear ℂ] (L : F.LeftLinear C) :
    ∃ b : F ≅ F, ∀ (X : C) (m : M), IsCoisometry
      (X ⊴ₗ b.inv.app m ≫ line L X m ≫ b.hom.app (X ⊙ₗ m)) := by
  obtain ⟨d,hd,a,ha⟩ := defect_power h L sM sN
  obtain ⟨r,hr⟩ := natural_root sM a⁻¹ (show 0 < 2*d by omega)
  let b : F ≅ F := F.leftUnitor.symm ≪≫ Functor.isoWhiskerRight r.asIso.symm F ≪≫ F.leftUnitor
  have bin (m : M) : b.inv.app m = F.map (r.asIso.hom.app m) := by simp [b]
  have bh (m : M) : b.hom.app m = F.map (r.asIso.inv.app m) := by simp [b]
  refine ⟨b,fun X m => ?_⟩
  rw [bin,bh]
  erw [reassoc_of% (line_nat L X (r.asIso.hom.app m)),← F.map_comp]
  apply coisometry_of_root (line L X m) _ hd (boundary_normal h r X m) (boundary_commute h L r X m)
  change boundary F X m r ^ (2*d) * defect L X m ^ d = 1
  rw [← map_pow,hr,ha,← map_mul,inv_mul_cancel,map_one]

omit h in
/-- Reutter, Theorem 8. The comparison is an isomorphism of module functors. -/
theorem equivalence (E : ModuleEquivalence C M N) :
    ∃ (G : ModuleEquivalence C M N), Nonempty (E.toModuleFunctor ≅ G.toModuleFunctor) ∧
      PreservesDagger G.toFunctor ∧ ∀ (X : C) (m : M), IsUnitaryIso
        (Functor.LeftLinear.μₗIso G.toFunctor X m) := by
  let := Functor.additive_of_preserves_binary_products E.toFunctor
  let := ModuleFunctor.linearOfAction ℂ E.toModuleFunctor
  obtain ⟨G,i,p⟩ := dagger_model E.toFunctor sM
  let := Functor.isEquivalence_of_iso i
  let := Functor.additive_of_iso i
  let := Functor.linear_of_iso ℂ i
  obtain ⟨b,hb⟩ := normalize p sM sN (ModuleFunctor.transportLinear C i)
  let j := i ≪≫ b
  let L := ModuleFunctor.transportLinear C j
  let H : ModuleEquivalence C M N := { toFunctor := G, linear := L }
  have eq (X : C) (m : M) : line L X m =
      X ⊴ₗ j.inv.app m ≫ μₗ E.toFunctor X m ≫ j.hom.app (X ⊙ₗ m) := rfl
  refine ⟨H,⟨ModuleFunctor.isoMk j ?_ ?_⟩,p,fun X m => ?_⟩
  · intro X m
    change _ = X ⊴ₗ j.hom.app m ≫ line L X m
    rw [eq,← actionHomRight_comp_assoc,j.hom_inv_id_app,actionHomRight_id,Category.id_comp]
  · intro X m
    change line L X m ≫ j.inv.app (X ⊙ₗ m) = _
    rw [eq]
    simp
  · apply IsCoisometry.unitary
    change IsCoisometry (line L X m)
    rw [eq]
    have z := hb X m
    change IsCoisometry (X ⊴ₗ b.inv.app m ≫
      (X ⊴ₗ i.inv.app m ≫ μₗ E.toFunctor X m ≫ i.hom.app (X ⊙ₗ m)) ≫ b.hom.app (X ⊙ₗ m)) at z
    simpa only [j,Iso.trans_inv,Iso.trans_hom,NatTrans.comp_app,actionHomRight_comp,
      Category.assoc] using z

end CatLib.Unitary.Modules
