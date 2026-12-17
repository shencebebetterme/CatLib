/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:40:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarMap
public import Mathlib.Algebra.Homology.ShortComplex.Linear

/-! # Scalar multiplication and eigenvalues on Hochschild homology

If an algebra endomorphism scales a coefficient by s and a homology class
by t, it scales their product by st. No finite dimensionality is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [BraidedCategory C] [IsCommMonObj B] [Abelian C] [MonoidalPreadditive C]
    {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C] (p : Rotation k C)
    [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)]
local notation "P" => Bimod.regular (Mon.mk B)
local notation "K" => invariantComplex B p P

theorem coefficient_smul (a : 𝟙_ C ⟶ B) (s : k) (n : ℕ) :
    homologyMap (coefficient B p P (s • a)) n =
      s • homologyMap (coefficient B p P a) n := by
  let S := shortComplexFunctor (ModuleCat k) (ComplexShape.down ℕ) n
  have h : S.map (coefficient B p P (s • a)) = s • S.map (coefficient B p P a) := by
    have eq (i : ℕ) : (coefficient B p P (s • a)).f i = s • (coefficient B p P a).f i := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (coefficient B p P (s • a)).f i x = s • (coefficient B p P a).f i x
      rw [coefficient_apply, coefficient_apply, Invariant.left_smul, Linear.comp_smul]
    exact ShortComplex.hom_ext _ _ (eq _) (eq _) (eq _)
  unfold homologyMap
  rw [h, ShortComplex.homologyMap_smul]

theorem mapChains_eigen (f : B ⟶ B) (hf : (f ⊗ₘ f) ≫ μ[B] = μ[B] ≫ f)
    (n : ℕ) {s t : k} {a : 𝟙_ C ⟶ B} {z : (K).homology n} (ha : a ≫ f = s • a)
    (hz : homologyMap (mapChains f hf p) n z = t • z) :
    homologyMap (mapChains f hf p) n (homologyMap (coefficient B p P a) n z) =
      (s * t) • homologyMap (coefficient B p P a) n z := by
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, mapChains_scalar, ha, homologyMap_comp,
    ModuleCat.comp_apply, hz, coefficient_smul]
  change s • (homologyMap (coefficient B p P a) n).hom (t • z) = _
  rw [map_smul, mul_smul]

end CatLib.Frobenius.Hochschild.Bar
