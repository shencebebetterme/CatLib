/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:42:07 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Pattern

/-! # Integer character values forced by unequal ordinary masses -/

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

namespace Pattern
variable {p} (P : Pattern (ρ:=ρ) p)

theorem support (f : L → ℂ) :
    ∑ l ∈ S, f l = f P.j + f P.k + f P.i + f P.pair.b + f P.pair.a := by
  have a := P.pair.left.one
  have b := P.pair.right.one
  have w := P.two
  have ma := mem P.pair.a (by omega)
  have mb := mem_erase.mpr ⟨P.pair.ne.symm,mem P.pair.b (by omega)⟩
  have mi : P.i ∈ ((S).erase P.pair.a).erase P.pair.b := mem_erase.mpr ⟨by
    intro e; rw [e,b] at w; contradiction,mem_erase.mpr ⟨by
    intro e; rw [e,a] at w; contradiction,mem _ (by omega)⟩⟩
  rw [← sum_erase_add _ _ ma,← sum_erase_add _ _ mb,← sum_erase_add _ _ mi,
    P.rest,sum_insert (by simp [P.jk]),sum_singleton]

theorem total (hs : p.IsSpherical) : 1 + 2 * P.t + P.b + P.c = N := by
  have e := support_dimension p hs
  rw [P.support,P.pair.left.one,P.pair.right.one,P.two,P.row.one,P.col.one,
    Nat.cast_one,Nat.cast_ofNat,one_mul,one_mul,one_mul,one_mul] at e
  have t : 1 + 2 * (P.t : ℂ) + P.b + P.c = (N : ℂ) := by
    apply mul_right_cancel₀ (sphericalGlobalDimension_ne_zero p hs)
    linear_combination (N : ℂ) * e - P.bj - P.ck - 2 * P.ti - P.pair.total
  exact_mod_cast t

theorem killed : P.χ (of ρ.rep) = 0 ∧ P.ξ (of ρ.rep) = 0 :=
  ⟨P.pair.exhaust _ _ P.row P.ja P.jb,P.pair.exhaust _ _ P.col P.ka P.kb⟩

theorem values (hs : p.IsSpherical) :
    (P.b : ℂ) * P.χ V = (N : ℂ) ∧ (P.c : ℂ) * P.ξ V = (N : ℂ) := by
  constructor
  · apply mul_right_cancel₀ (sphericalGlobalDimension_ne_zero p hs)
    linear_combination (N : ℂ) * P.row.value hs - P.χ V * P.bj
  · apply mul_right_cancel₀ (sphericalGlobalDimension_ne_zero p hs)
    linear_combination (N : ℂ) * P.col.value hs - P.ξ V * P.ck

include P in
theorem ordinary (l : L) (φ : K →+* ℂ) (w : Line p l φ) (z : φ (of ρ.rep) = 0) :
    φ = P.χ ∨ φ = P.ξ := by
  have m := mem l (by rw [w.one]; decide)
  have a : l ≠ P.pair.a := by
    rintro rfl
    exact P.pair.first ((congrArg (fun f : K →+* ℂ => f (of ρ.rep)) (P.pair.left.unique w)).trans z)
  have b : l ≠ P.pair.b := by
    rintro rfl
    exact P.pair.second ((congrArg (fun f : K →+* ℂ => f (of ρ.rep)) (P.pair.right.unique w)).trans z)
  have i : l ≠ P.i := by intro e; have q := w.one; rw [e,P.two] at q; contradiction
  have hl := mem_erase.mpr ⟨i,mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,m⟩⟩⟩
  rw [P.rest,mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact .inl (w.unique P.row)
  · exact .inr (w.unique P.col)

theorem integers (hs : p.IsSpherical) (ne : P.b ≠ P.c) (a : K) :
    (∃ m : ℤ, (m:ℂ) = P.χ a) ∧ (∃ m : ℤ, (m:ℂ) = P.ξ a) := by
  have eq := P.values hs
  have nz : (N : ℂ) ≠ 0 := by
    have q := P.total hs
    have pos := P.tp
    have u := P.bp
    have v := P.cp
    exact_mod_cast (show N ≠ 0 by omega)
  have sep : P.χ V ≠ P.ξ V := by
    intro e
    have h := eq.1
    rw [e] at h
    have nv := right_ne_zero_of_mul (eq.2 ▸ nz : (P.c : ℂ) * P.ξ V ≠ 0)
    exact ne (by exact_mod_cast mul_right_cancel₀ nv (h.trans eq.2.symm))
  have fix (φ : K →+* ℂ) (t : ℤ) (f : (t : ℂ) * φ V = (N : ℂ)) (z : φ (of ρ.rep) = 0)
      (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (φ a) = φ a := by
    let ψ := σ.toRingEquiv.toRingHom.comp φ
    obtain ⟨l,w⟩ := line_of_character p hs ψ
    have g := congrArg σ f
    rw [map_mul,map_intCast,map_intCast] at g
    have nt := left_ne_zero_of_mul (f ▸ nz : (t : ℂ) * φ V ≠ 0)
    have e : ψ V = φ V := mul_left_cancel₀ nt (g.trans f.symm)
    have u : ψ (of ρ.rep) = 0 := by change σ (φ _) = _; rw [z,map_zero]
    have eq' : ψ = φ := by
      rcases P.ordinary l ψ w u with h|h <;>
        rcases P.ordinary _ φ (line_of_character p hs φ).choose_spec z with k|k <;>
        rw [h,k] at e ⊢ <;> first | contradiction | exact (sep e.symm).elim
    exact DFunLike.congr_fun eq' a
  exact ⟨integer_of_fixed_complex (grothendieck_character_isIntegral _ _) (fix _ _ eq.1 P.killed.1),
    integer_of_fixed_complex (grothendieck_character_isIntegral _ _) (fix _ _ eq.2 P.killed.2)⟩

end Pattern
end Eight

end CatLib.IsNearIntegralAt
