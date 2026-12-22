/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:51:39 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Sorted
public import CatLib.FusionCategory.NearIntegral.Eight.Enumeration
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Codegree.CharacterBound

/-! # The trace and local tests on each ordinary nonunit column -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

local notation "U" => centralInductionObj ℂ (𝟙_ C)

local notation "K" => GrothendieckRing C
local notation "V" => averageUnit (C:=C)
local notation "S" => inducedUnitSupport (C:=C)

namespace Eight
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1

local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "T" => univ.erase ρ
local notation "R" => (univ.erase ρ).erase (fusionUnitClass (C:=C) ℂ)
variable {p}


open scoped ComplexConjugate
open Pattern

structure Data (P : Pattern (ρ:=ρ) p) where
  a : I → ℤ
  b : I → ℤ
  va : ∀ i, (a i : ℂ) = P.χ (of i.rep)
  vb : ∀ i, (b i : ℂ) = P.ξ (of i.rep)

namespace Data
variable {P : Pattern (ρ:=ρ) p} (W : Data P)

theorem exists_of_ne (hs : p.IsSpherical) (ne : P.b ≠ P.c) : Nonempty (Data P) := by
  choose a ha using fun i : I => (P.integers hs ne (of i.rep)).1
  choose b hb using fun i : I => (P.integers hs ne (of i.rep)).2
  exact ⟨⟨a,b,ha,hb⟩⟩

def entry (i : I) : Entry := ⟨n i,W.a i,W.b i⟩
def label (i : I) : Label := ⟨W.entry i,P.y i⟩

theorem trace (hs : p.IsSpherical) (l : I) (hl : l ∈ R) :
    P.t * (simpleBasis ℂ).repr V l =
      P.t * (W.entry l).lin - 2 * (W.entry l).res P.sizes := by
  have m := P.average hs l (mem_erase.mp (mem_erase.mp hl).2).1
    (by rw [unit_coeff,ite_eq_right (mem_erase.mp hl).1])
  rw [← W.va,← W.vb,map_intCast,map_intCast] at m
  unfold Entry.lin Entry.res
  dsimp only [entry,sizes]
  exact_mod_cast m

omit [Fintype (SimpleClass (Center C))] in
theorem lower (l : I) : n l ≤ (simpleBasis ℂ).repr V l := by
  rw [averageUnit_coefficient]
  simp_rw [← of_tensor,repr_of]
  exact single_le_sum (f:=fun j : I => (Module.finrank ℂ (j.rep ⟶ l.rep ⊗ j.rep) : ℤ))
    (fun _ _ => Int.natCast_nonneg _) (mem_univ ρ)

omit [Fintype (SimpleClass (Center C))] in
include h in
theorem inv (l : I) (hl : l ≠ ρ) (e : n l = 1) : IsTensorInvertible l.rep := by
  apply tensorInvertible_of_fusionFPDim_sq ℂ
  rw [h.fusion_natural hl]
  dsimp only at e
  rw [show fusionMultiplicity ℂ l.rep ρ.rep ρ.rep = 1 by omega,Nat.cast_one,one_pow]

omit [Fintype (SimpleClass (Center C))] in
theorem sign (l : I) (e : IsTensorInvertible l.rep) (χ : K →+* ℂ) (k : ℤ)
    (w : (k : ℂ) = χ (of l.rep)) : k * k = 1 := by
  obtain ⟨_,_⟩ := e.pairing_isIso (l.repᘁ : C)
  have s : χ (of l.rep) * conj (χ (of l.rep)) = 1 := by
    rw [← character_dual_eq_conjugate,← map_mul,← of_tensor,
      ← of_iso (asIso (η_ l.rep (l.repᘁ : C))),of_unit,map_one]
  rw [← w,map_intCast] at s
  exact_mod_cast s

include h in
theorem valid (hs : p.IsSpherical) (l : I) (hl : l ∈ R) :
    (W.entry l).valid P.sizes = true := by
  have e := W.trace hs l hl
  have le := mul_le_mul_of_nonneg_left (lower (ρ:=ρ) l) P.tp.le
  unfold Entry.valid
  apply decide_eq_true
  refine ⟨or_iff_not_imp_left.mpr ?_,?_,?_⟩
  · intro w
    have v := inv h l (mem_erase.mp (mem_erase.mp hl).2).1 (not_not.mp w)
    exact ⟨sign l v P.χ _ (W.va l),sign l v P.ξ _ (W.vb l)⟩
  · apply Int.emod_eq_zero_of_dvd
    exact ⟨(W.entry l).lin - (simpleBasis ℂ).repr V l, by change _ = P.t * _; linear_combination e⟩
  · change _ ≤ P.t * (n l + W.a l + W.b l)
    unfold Entry.lin at e
    dsimp only [entry] at e ⊢
    linarith

end Data
end Eight

end CatLib.IsNearIntegralAt
