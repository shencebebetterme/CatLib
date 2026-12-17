/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:51:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarComparison
public import CatLib.FusionCategory.Frobenius.HochschildPeriod
import Mathlib.Tactic.Abel

/-! # Periods on the invariant bar complex

For the argument in §4.4 it suffices that the support of the period
lies in degrees where the ordinary comparison is onto. The high-degree
surjectivity and the geometric construction of the period remain separate.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    {k : Type*} [Field k] [Abelian C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] (p : Rotation k C)
local notation "Reg" => Bimod.regular (Mon.mk B)

/-- Support in a given space of homology classes. One can take w to
be the projection of z to the multidegree of the period. -/
def Supported (piece : Submodule k ((invariantComplex B p Reg).homology 3))
    (ξ : ChainsThree B →ₗ[k] k) : Prop :=
  ∀ z : ChainsThree B, boundary B p Reg 2 z = 0 →
    ∃ (w : ChainsThree B) (hw : boundary B p Reg 2 w = 0),
      classThree B p w hw ∈ piece ∧ ξ w = ξ z

/-- Factor the period through the third differential. -/
theorem period_factors (piece : Submodule k ((invariantComplex B p Reg).homology 3))
    (hs : piece ≤ LinearMap.range (mapThree B p).hom)
    (ξ : ChainsThree B →ₗ[k] k) (hξ : Supported B p piece ξ)
    (h₄ : ∀ f : ChainsFour B, ξ (boundary B p Reg 3 f) = 0)
    (hR : ∀ a b c d : 𝟙_ C ⟶ B, ξ (pair (pair (pair a b) c) d) = 0) :
    ∃ φ : (𝟙_ C ⟶ (B ⊗ B) ⊗ B) →ₗ[k] k, ∀ z : ChainsThree B,
      ξ z = φ (boundary B p Reg 2 z) := by
  have h : LinearMap.ker (boundary B p Reg 2) ≤ LinearMap.ker ξ := by
    intro z hz
    obtain ⟨w, hw, hmem, he⟩ := hξ z hz
    obtain ⟨x, _, y, hy⟩ := (classThree_in_range_iff B p w hw).mp (hs hmem)
    have hx : ξ (compareThree B k x) = 0 :=
      LinearMap.congr_fun ((vanishes_on_ordinary_iff B k ξ).mpr hR) x
    have e := congrArg ξ hy
    rw [map_sub, hx, sub_zero, he, h₄] at e
    exact e
  obtain ⟨φ, hφ⟩ := factors_of_ker_le (boundary B p Reg 2) ξ h
  exact ⟨φ, fun z => LinearMap.congr_fun hφ z⟩

/-- The two endpoint sums, with the final slot rotated across the cut.
This formulation also applies to an infinite ind-algebra. -/
theorem period_endpoints (piece : Submodule k ((invariantComplex B p Reg).homology 3))
    (hs : piece ≤ LinearMap.range (mapThree B p).hom)
    (ξ : ChainsThree B →ₗ[k] k) (hξ : Supported B p piece ξ)
    (h₄ : ∀ f : ChainsFour B,
      ξ (f ≫ μ[B] ▷ B ▷ B ▷ B) - ξ (f ≫ right B B ▷ B ▷ B) +
      ξ (f ≫ right B (B ⊗ B) ▷ B) - ξ (f ≫ right B ((B ⊗ B) ⊗ B)) +
      ξ (p.rot (((B ⊗ B) ⊗ B) ⊗ B) B f ≫ extend B (extend B (extend B μ[B]))) = 0)
    (hR : ∀ a b c d : 𝟙_ C ⟶ B, ξ (pair (pair (pair a b) c) d) = 0) :
    ∃ φ : (𝟙_ C ⟶ (B ⊗ B) ⊗ B) →ₗ[k] k, ∀ f : ChainsThree B,
      ξ f = (φ (f ≫ μ[B] ▷ B ▷ B) + φ (f ≫ right B (B ⊗ B))) -
        (φ (f ≫ right B B ▷ B) + φ (p.rot ((B ⊗ B) ⊗ B) B f ≫ extend B (extend B μ[B]))) := by
  have hv (f : ChainsFour B) : ξ (boundary B p Reg 3 f) = 0 := by
    rw [boundary_four, map_add, map_sub, map_add, map_sub]
    exact h₄ f
  obtain ⟨φ,hφ⟩ := period_factors B p piece hs ξ hξ hv hR
  refine ⟨φ, fun f => ?_⟩
  rw [hφ, boundary_three, map_sub, map_add, map_sub]
  abel

end CatLib.Frobenius.Hochschild.Bar
