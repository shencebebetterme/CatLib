/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:39:03 +08:00
-/
import integrations.gln.SpecifiedBraids
import integrations.gln.PencilPartners
import Lean.Util.CollectAxioms

/-! # Transport along the pure braid tower

The same Artin identification works for every pair. Adapted from
AnabelianGeometry/GrothendieckTeichmuller/ProfiniteGroups/GrothendieckTeichmuller/Part02.lean
and AnabelianGeometry/GrothendieckTeichmuller/ProfiniteGroups/GrothendieckTeichmuller/Part03.lean
of constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). -/

noncomputable section
namespace CatLib.Frobenius.Gln.Pencils
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open CatLib.Frobenius.Pencil
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

theorem artin_property : ArtinProperty := by
  have c := LvC_holds
  have t := artin
  exact ⟨bh, c.art w1_holds₂ fibr.completionFactA fibr.hMkK fibr.hTurnC
    (c.ar1 t.hRk t.braidFirstLemma t.braidFourthLemma t.braidFactB
      (c.cos t.braidPermutation₂ t.hEr)
      (c.cox t.braidPermutation₂ t.hPos P1.p1_all.auxiliaryDatum))
    (c.ar2 w1_holds₂ t.hRk t.braidSixthLemma fibr.hTurnC)⟩

theorem artin_exists : ∃ ρ, ArtinModuliData ρ :=
  rhoM_holds (kerOf_holds w1_holds₂) (rhoOf_holds (kerOf_holds w1_holds₂)) artin_property

variable {m : ProfiniteInt₃} {f : F2} {s : Operator} {ρ : AuxiliaryTeichmullerType}
  {B : Fam}

theorem Spec.link (spec : Spec m f s) (h : IsGrothendieckTeichmullerPair m f)
    (r : ArtinModuliData ρ) :
    ∃ B, Sys m B ∧ Link ρ (restriction s) B ∧ Tri B (act m f) := by
  obtain ⟨a,t⟩ := spec.system h
  obtain ⟨B,hB,l⟩ := braidTowerFact1_holds ρ m _ r a
  have eru := LvC_holds.eru w1_holds₂ artin.braidPermutation₂ artin.hEr
  exact ⟨B,⟨hB,braidTowerFact2_holds eru ρ m _ B r a hB l,
    braidTowerFact3_holds ρ m _ B r a hB l⟩,l,braid_tt_holds ρ m _ B _ r a hB l t⟩

theorem at_rank (r : ArtinModuliData ρ) (l : Link ρ (restriction s) B)
    (a : M (Fin (n+1))) :
    ∃ v ∈ AuxiliaryBraidTypeOfRank n, ∀ p ∈ P a a,
      ρ n (B _ p) = v * s n (ρ n p) * v⁻¹ := by
  obtain ⟨v,hv,d⟩ := l _ n (Equiv.refl _) a
  have e (g : G (M (Fin (n+1)))) :
      profinitePathMap (fg (Equiv.refl _).toEmbedding) g = g := by
    rw [show (Equiv.refl (Fin (n+1))).toEmbedding = .refl _ from rfl,
      ForgetfulMapSurjective.fg_refl,gmap_id_apply]
  refine ⟨v,hv,fun p hp => ?_⟩
  have eq := d p (mem_Pi.mpr hp) ⟨_,(r.bij n a a).mapsTo hp⟩
    (congrArg (ρ n) (e p)).symm
  rw [e] at eq
  exact eq

def back (H : Cover (n+1)) (ρ : AuxiliaryTeichmullerType) :=
  (ρ n).comp (profinitePathMap (front H))

theorem back_onto (r : ArtinModuliData ρ) {H : Cover (n+1)} (z : Y H) :
    SurjOn (back H ρ) (P z z) (AuxiliaryBraidTypeOfRank n) :=
  (r.bij _ _ _).surjOn.comp (front_onto H z)

theorem back_mem (r : ArtinModuliData ρ) {H : Cover (n+1)} {z : Y H} {g : G (Y H)}
    (hg : g ∈ P z z) : back H ρ g ∈ AuxiliaryBraidTypeOfRank n :=
  (r.bij _ _ _).mapsTo (P.map (front H) hg)

theorem back_action (r : ArtinModuliData ρ) (l : Link ρ (restriction s) B)
    {H : Cover (n+1)} {z : Y H} {b : G (M (Fin (n+1)))}
    (hb : b ∈ P (front H z) (front H z)) :
    ∃ v ∈ AuxiliaryBraidTypeOfRank n, ∀ p ∈ P z z, ∀ p',
      profinitePathMap (front H) p' = b * B _ (profinitePathMap (front H) p) * b⁻¹ →
        back H ρ p' = v * s n (back H ρ p) * v⁻¹ := by
  obtain ⟨a,ha,u⟩ := at_rank r l (front H z)
  refine ⟨_,mul_mem ((r.bij _ _ _).mapsTo hb) ha,fun p hp p' e => ?_⟩
  change ρ n (profinitePathMap (front H) p') = ρ n b * a *
    s n (ρ n (profinitePathMap (front H) p)) * _
  rw [e,map_mul,map_mul,
    map_inv,u _ (P.map _ hp)]
  group

open Lean in
run_cmd do
  for name in [``artin_exists, ``Spec.link, ``back_action] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Pencils
