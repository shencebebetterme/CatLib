/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:34:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarScalars

/-! # Functoriality of invariant Hochschild chains

A multiplicative morphism acts on all tensor positions, including
the first. It intertwines the scalar action via the same morphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C] {B A : C} [MonObj B] [MonObj A]
    (f : B ⟶ A) (hf : (f ⊗ₘ f) ≫ μ[A] = μ[B] ≫ f)
local notation "P" => Bimod.regular (Mon.mk B)
local notation "Q" => Bimod.regular (Mon.mk A)

def mapWord : (n : ℕ) → (word B P n).X ⟶ (word A Q n).X
  | 0 => f
  | n+1 => mapWord n ⊗ₘ f

theorem mapWord_succ (n : ℕ) : mapWord f (n+1) = mapWord f n ⊗ₘ f := rfl

include hf

theorem mapWord_left (n : ℕ) :
    (f ⊗ₘ mapWord f n) ≫ (word A Q n).actLeft = (word B P n).actLeft ≫ mapWord f n := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [mapWord_succ]
    change _ ≫ extend A (word A Q n).actLeft = extend B (word B P n).actLeft ≫ _
    rw [extend, extend, associator_inv_naturality_assoc, tensorHom_comp_whiskerRight,
      Category.assoc, whiskerRight_comp_tensorHom, ih]

theorem mapWord_right (n : ℕ) :
    (mapWord f n ⊗ₘ f) ≫ (word A Q n).actRight = (word B P n).actRight ≫ mapWord f n := by
  cases n with
  | zero => exact hf
  | succ n =>
    rw [mapWord_succ]
    change _ ≫ right A (word A Q n).X = right B (word B P n).X ≫ _
    rw [right, right, associator_naturality_assoc, tensorHom_comp_whiskerLeft,
      Category.assoc, whiskerLeft_comp_tensorHom, hf]

variable [Abelian C] [MonoidalPreadditive C]
attribute [local instance] bimodPreadditive

theorem mapWord_d (n : ℕ) :
    mapWord f (n+1) ≫ (d A Q n).hom = (d B P n).hom ≫ mapWord f n := by
  induction n with
  | zero => rw [d_zero, d_zero]; exact hf
  | succ n ih =>
    have h (Y : C) [MonObj Y] (M : Bimod (Mon.mk Y) (Mon.mk Y)) :
        (d Y M (n+1)).hom = ((stepFunctor Y).map (d Y M n)).hom +
          (-1 : ℤ) ^ (n+1) • (last Y (word Y M (n+1))).hom := by
      rw [d_succ]; rfl
    rw [h, h, Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp]
    apply congrArg₂ (· + ·)
    · change (mapWord f (n+1) ⊗ₘ f) ≫ (d A Q n).hom ▷ A =
        (d B P n).hom ▷ B ≫ (mapWord f n ⊗ₘ f)
      rw [tensorHom_comp_whiskerRight, ih, whiskerRight_comp_tensorHom]
    · exact congrArg ((-1 : ℤ) ^ (n+1) • ·) (mapWord_right f hf (n+1))

variable {k : Type*} [Field k] [Linear k C] (p : Rotation k C)

theorem mapWord_boundary (n : ℕ) (x : chains B P (n+1)) :
    boundary A p Q n (x ≫ mapWord f (n+1)) = boundary B p P n x ≫ mapWord f n := by
  rw [boundary_apply, boundary_apply, Category.assoc, mapWord_d f hf,
    Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc x (d B P n).hom,
    Rotation.cyclic_apply, Rotation.cyclic_apply, mapWord_succ, MonoidalCategory.tensorHom_def,
    ← Category.assoc x (mapWord f n ▷ B), p.rest, p.first, Category.assoc, Category.assoc,
    ← Category.assoc (B ◁ mapWord f n), ← MonoidalCategory.tensorHom_def', mapWord_left f hf, Category.assoc]

/-- The chain map acts on all slots of each invariant tensor. -/
def mapChains : invariantComplex B p P ⟶ invariantComplex A p Q where
  f n := ModuleCat.ofHom (Linear.rightComp k (𝟙_ C) (mapWord f n))
  comm' i j hij := by
    have e : j+1 = i := hij
    subst i
    simp only [invariantComplex, ChainComplex.of, ChainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext (mapWord_boundary f hf p j))

omit [Abelian C] [MonoidalPreadditive C] in
theorem mapWord_scalar (a : 𝟙_ C ⟶ B) (n : ℕ) :
    Invariant.left B (word B P n) a ≫ mapWord f n =
      mapWord f n ≫ Invariant.left A (word A Q n) (a ≫ f) := by
  rw [Invariant.comp_left, Invariant.left, Category.assoc, Category.assoc,
    ← mapWord_left f hf, whiskerRight_comp_tensorHom_assoc]

variable [BraidedCategory C] [IsCommMonObj B] [IsCommMonObj A]
    [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)]
    [PreservesFiniteColimits (tensorLeft A)] [PreservesFiniteColimits (tensorRight A)]

theorem mapChains_scalar (a : 𝟙_ C ⟶ B) :
    coefficient B p P a ≫ mapChains f hf p = mapChains f hf p ≫ coefficient A p Q (a ≫ f) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (coefficient B p P a).f n x ≫ mapWord f n =
    (coefficient A p Q (a ≫ f)).f n (x ≫ mapWord f n)
  rw [coefficient_apply, coefficient_apply, Category.assoc, mapWord_scalar f hf, Category.assoc]

end CatLib.Frobenius.Hochschild.Bar
