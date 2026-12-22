/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:15:36 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.CutProjector
public import CatLib.FusionCategory.IsotypicBasis

/-! # Bounds on the ordinary multiplicities of a compressed constituent -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open FusionCenter InducedUnit CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "U" => centralInductionObj ℂ (𝟙_ C)
local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
variable {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
variable (p : PivotalStructure C)
set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
open Semisimple

include h in
theorem piece_basis (hs : p.IsSpherical) {B : Center C} (s : B ⟶ U) (r : U ⟶ B)
    (sr : s ≫ r = 𝟙 B) (t : B ⟶ U) (z : t ≫ transferEnd ℂ p ρ.rep = 0) :
    piece ρ s r ≫ t.f = t.f ≫ cut ρ := by
  have e := h.cut_comm p hs (r ≫ t) (by rw [Category.assoc,z,comp_zero])
  have sr' : s.f ≫ r.f = 𝟙 B.1 := congrArg (fun t : B ⟶ B => t.f) sr
  rw [Center.comp_f] at e
  unfold piece
  rw [Category.assoc,Category.assoc,e,Category.assoc,← Category.assoc s.f,sr',Category.id_comp]

theorem orthogonal_summands {D : Type*} [Category* D] [FusionCategory ℂ D] (b : SimpleClass D) (V : D) :
    let J := Fin (Module.finrank ℂ (b.rep ⟶ V))
    ∃ (f : J → (b.rep ⟶ V)) (g : J → (V ⟶ b.rep)),
      ∀ a c, f a ≫ g c = if a = c then 𝟙 b.rep else 0 := by
  let f := Module.finBasis ℂ (b.rep ⟶ V)
  refine ⟨f,projectionOfBasis ℂ b f,fun a c => ?_⟩
  rw [comp_projectionOfBasis]
  by_cases ac : a = c
  · simp [ac]
  · simp [ac,Ne.symm ac]

attribute [local instance] fusionCategory_center FusionCategory.center

include h in
theorem piece_bound (hs : p.IsSpherical) (b : SimpleClass (Center C))
    (s : b.rep ⟶ U) (r : U ⟶ b.rep) (sr : s ≫ r = 𝟙 b.rep)
    (z : ∀ t : b.rep ⟶ U, t ≫ transferEnd ℂ p ρ.rep = 0)
    {Y : C} (u : Y ⟶ b.rep.1) (v : b.rep.1 ⟶ Y)
    (uv : u ≫ v = 𝟙 Y) (vu : v ≫ u = piece ρ s r) (X : C) :
    Module.finrank ℂ (b.rep ⟶ U) * Module.finrank ℂ (X ⟶ Y) ≤
      Module.finrank ℂ (X ⟶ (W) ρ) := by
  let J := Fin (Module.finrank ℂ (b.rep ⟶ U))
  obtain ⟨f,g,pairing⟩ := orthogonal_summands b U
  let i (j : J) := u ≫ (f j).f ≫ biproduct.π (W) ρ
  let q (j : J) := biproduct.ι (W) ρ ≫ (g j).f ≫ v
  have pair (a c : J) : i a ≫ q c = if a = c then 𝟙 Y else 0 := by
    have e : (f a).f ≫ (g c).f = if a = c then 𝟙 b.rep.1 else 0 := by
      have d := congrArg (fun t : b.rep ⟶ b.rep => t.f) (pairing a c)
      split <;> rename_i hn
      · rw [ite_eq_left hn] at d
        exact d
      · rw [ite_eq_right hn] at d
        exact d
    have d : u ≫ (f a).f ≫ cut ρ = u ≫ (f a).f := by
      rw [← h.piece_basis p hs s r sr _ (z _),← vu,← Category.assoc,← Category.assoc,uv,Category.id_comp]
    calc
      _ = (u ≫ (f a).f ≫ cut ρ) ≫ (g c).f ≫ v := by simp [i,q,cut,Category.assoc]
      _ = _ := by rw [d,Category.assoc,← Category.assoc (f a).f,e];split <;> simp [uv]
  let F : (J → (X ⟶ Y)) →ₗ[ℂ] (X ⟶ (W) ρ) :=
    { toFun := fun x => ∑ j, x j ≫ i j
      map_add' := by intros; simp [Preadditive.add_comp,sum_add_distrib]
      map_smul' := by intros; simp [Linear.smul_comp,Finset.smul_sum] }
  have inj : Function.Injective F := by
    have left (x : J → (X ⟶ Y)) (c : J) : F x ≫ q c = x c := by
      change (∑ j, x j ≫ i j) ≫ q c = _
      rw [Preadditive.sum_comp,sum_eq_single_of_mem c (mem_univ _)]
      · simp [pair]
      · intro j _ n
        simp [pair,n]
    exact fun x y e => funext fun c =>
      (left x c).symm.trans ((congrArg (· ≫ q c) e).trans (left y c))
  have d := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_pi_fintype,J] using d

end CatLib.IsNearIntegralAt
