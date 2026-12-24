/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:34:09 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Class
public import CatLib.CategoryTheory.Homological.ModuleTransport

/-! # Representatives after lifting module cochains to a larger universe
-/

@[expose] public section
noncomputable section
namespace CatLib.CochainOf
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {k : Type*} [CommRing k]

section
variable (F : ModuleCat.{v} k ⥤ ModuleCat.{u} k) [F.Additive] [F.PreservesHomology]

open HomologicalComplex

@[reassoc]
theorem lift_π (S : ShortComplex (ModuleCat.{v} k)) :
    F.map S.homologyπ ≫ (S.mapHomologyIso F).inv =
      (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ := by
  rw [S.leftHomologyData.mapHomologyIso_eq F, S.leftHomologyData.mapCyclesIso_eq F]
  simp only [Iso.trans_inv, CategoryTheory.Functor.mapIso_inv, Iso.symm_inv, assoc,
    ← CategoryTheory.Functor.map_comp_assoc, ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
  rw [CategoryTheory.Functor.map_comp, assoc]
  exact congrArg (_ ≫ ·) (S.leftHomologyData.map F).π_comp_homologyIso_inv

@[reassoc]
theorem lift_i (S : ShortComplex (ModuleCat.{v} k)) :
    (S.mapCyclesIso F).inv ≫ (S.map F).iCycles = F.map S.iCycles := by
  rw [← ShortComplex.mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]

end

open HomologicalComplex

variable {M : ℕ → ModuleCat.{v} k} {N : ℕ → ModuleCat.{max u v} k}
  (d : ∀ n, M n ⟶ M (n+1)) (sq : ∀ n, d n ≫ d (n+1) = 0)
  (d' : ∀ n, N n ⟶ N (n+1)) (sq' : ∀ n, d' n ≫ d' (n+1) = 0)

local notation "K" => CochainComplex.of M d sq
local notation "L" => CochainComplex.of N d' sq'

/-- A map of complexes out of a universe lift acts on classes by
the specified map on representatives. -/
theorem lifted_classOf
    (φ : ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).obj (K) ⟶ L)
    (n : ℕ) (x : cycles d n) (y : cycles d' n) (h : φ.f n (ULift.up x.val) = y.val) :
    homologyMap φ n (ModuleTransport.liftHomologyEquiv.{u,v} (K) n (classOf d sq n x)) =
      classOf d' sq' n y := by
  let F := ModuleCat.uliftFunctor.{u,v} k
  let S := (K).sc n
  let A := (F.mapHomologicalComplex _).obj (K)
  let t := F.map (cyclesIso d sq n).hom ≫ (S.mapCyclesIso F).inv ≫ cyclesMap φ n
  have ht : t ≫ (L).iCycles n = F.map (ModuleCat.ofHom (cycles d n).subtype) ≫ φ.f n := by
    dsimp only [t]
    rw [assoc, assoc, cyclesMap_i]
    change _ ≫ (S.mapCyclesIso F).inv ≫ (S.map F).iCycles ≫ _ = _
    erw [lift_i_assoc, ← CategoryTheory.Functor.map_comp_assoc, cyclesIso_hom_i]
  have hc : t (ULift.up x) = (cyclesIso d' sq' n).hom y := by
    apply (ModuleCat.mono_iff_injective ((L).iCycles n)).mp inferInstance
    rw [← ConcreteCategory.comp_apply, ht, ← ConcreteCategory.comp_apply, cyclesIso_hom_i]
    exact h
  have e : F.map (ModuleCat.ofHom (classOf d sq n)) ≫ (S.mapHomologyIso F).inv ≫
      homologyMap φ n = t ≫ (L).homologyπ n := by
    change F.map ((cyclesIso d sq n).hom ≫ S.homologyπ) ≫ _ ≫ _ = _
    rw [CategoryTheory.Functor.map_comp, assoc, lift_π_assoc]
    change _ ≫ _ ≫ A.homologyπ n ≫ _ = _
    rw [homologyπ_naturality]
    simp only [t, assoc]
  exact (CategoryTheory.congr_fun e (ULift.up x)).trans (congrArg ((L).homologyπ n) hc)

end CatLib.CochainOf
