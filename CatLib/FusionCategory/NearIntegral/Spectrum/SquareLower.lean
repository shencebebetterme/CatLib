/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 19:56:51 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.PureSquare

/-! # Lower bound on the size of the Galois square -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1200000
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


namespace Spectrum
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ

namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
local notation "E" => fun j : SimpleClass (Center C) => D z * W.σ (D j)
local notation "S" => (r).sMatrix ℂ
local notation "g" => fun j : L => (fusionMultiplicity ℂ z.rep z.rep (SimpleClass.rep j) : ℤ)
include W


local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep


local notation "H" => Module.finrank ℂ (z.rep ⊗ z.rep ⟶ z.rep ⊗ z.rep)

omit W in
private theorem norm_aux {T : Type*} [Category* T] [FusionCategory ℂ T]
    [Fintype (SimpleClass T)] (v : SimpleClass T) :
    (Module.finrank ℂ (v.rep ⊗ v.rep ⟶ v.rep ⊗ v.rep) : ℤ) =
      ∑ i : SimpleClass T, (fusionMultiplicity ℂ v.rep v.rep i.rep : ℤ)^2 := by
  have w := hom_finrank_map_eq_sum_simples ℂ (𝟭 T) (v.rep ⊗ v.rep) (v.rep ⊗ v.rep)
  dsimp only [Functor.id_obj] at w
  rw [w,Nat.cast_sum]
  apply sum_congr rfl
  intro l _
  rw [← simple_hom_finrank_swap ℂ l.rep,Nat.cast_mul,sq]
  rfl

include h

theorem pure_occurs :
    ∃ i : L, A i = 0 ∧ 0 < g i := by
  by_contra! no
  have le := W.pure_mass h
  have q : (∑ j : L, if A j = 0 then (g j)^2 else 0) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    split_ifs with a
    · dsimp only
      rw [le_antisymm (no j a) (Int.natCast_nonneg _),sq,zero_mul]
    rfl
  rw [q] at le
  have pos := W.positive h
  omega

/-- In the fourth moment, the unit and z contribute 1 + f².
The remaining terms contribute at least 2f. -/
theorem square_lower : ((F : ℤ)+1)^2 ≤ (H : ℤ) := by
  have au : A (u) = 1 := (W.independent (b:=B (u)) (d:=0) (by
    rw [← decomp h p (u)];simpa using unit (p:=p) (C:=C))).1
  have eq := norm_aux z
  have az := (W.masses h).1
  have ne : z ≠ u := fun e => W.nontrivial (by rw [e];exact unit (p:=p))
  have gu : g (u) = 1 := by dsimp only; rw [fusionMultiplicity_unit,W.self_dual,ite_eq_left rfl]
  let c := fun j : L => (g j)^2 - if A j = 0 then (g j)^2 else 0
  have nonneg (j : L) : 0 ≤ c j := by
    dsimp only [c]
    split_ifs <;> simp
  have bound : c z + c (u) ≤ ∑ j, c j := by
    rw [← sum_erase_add _ _ (mem_univ (u)),← sum_erase_add _ _ (mem_erase.mpr ⟨ne,mem_univ _⟩)]
    gcongr
    exact le_add_of_nonneg_left (sum_nonneg (fun j _ => nonneg j))
  have cz : c z = (F:ℤ)^2 := by simp [c,az]
  have cu : c (u) = 1 := by simp only [c,au,ite_eq_right one_ne_zero,gu,sub_zero,one_pow]
  rw [cz,cu] at bound
  dsimp only [c] at bound
  rw [sum_sub_distrib,← eq] at bound
  linarith only [bound,W.pure_mass h]

end Column
end Spectrum
end CatLib.IsNearIntegralAt
