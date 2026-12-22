/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:03:47 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Graph
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.LinearCombination

/-! # Two affine actions with opposite linear parts give a bimodule cocycle -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.TwoFactors
open SubgroupDatum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {G Q k R : Type} [Group G] [Group Q] [Field k] [CommRing R]

/-- Translation and linear parts of an affine group action. -/
structure Affine (G R : Type) [Group G] [CommRing R] where
  shift : G → R
  scale : G →* R
  law (x y : G) : shift (x*y) = shift x + scale x * shift y

namespace Affine

variable (p q : G →* Q) (F J : Affine G R) (χ : R →+ Additive kˣ)

@[simp] theorem zero : F.shift 1 = 0 := by
  have t := F.law 1 1
  rw [one_mul,map_one,one_mul] at t
  exact (add_eq_left.mp t.symm)

def exponent (x y : graph p q) : R :=
  F.shift x.val.1 * J.scale x.val.2.unop⁻¹ * J.shift y.val.2.unop⁻¹

def cocycle (x y : graph p q) : kˣ := (χ (exponent p q F J x y)).toMul

theorem law_cocycle (dual : ∀ x y, p x = q y → F.scale x * J.scale y = 1) :
    IsSubgroupAlgebraCochain (fun _ _ _ => 1) (graph p q) (cocycle p q F J χ) := by
  intro x y z
  have e : exponent p q F J x y + exponent p q F J (x*y) z =
      exponent p q F J y z + exponent p q F J x (y*z) := by
    unfold exponent
    simp only [Subgroup.coe_mul,Prod.fst_mul,Prod.snd_mul,MulOpposite.unop_mul,
      mul_inv_rev,F.law,J.law,map_mul]
    have t := dual _ _ x.property
    linear_combination F.shift y.val.1 * J.scale y.val.2.unop⁻¹ * J.shift z.val.2.unop⁻¹ * t
  rw [one_mul]
  exact congrArg Additive.toMul ((map_add χ _ _).symm.trans
    ((congrArg χ e).trans (map_add χ _ _)))

theorem admissible [Finite G] [CharZero k] (sur : Function.Surjective p)
    (dual : ∀ x y, p x = q y → F.scale x * J.scale y = 1)
    (inj : Function.Injective χ)
    (sep : ∀ y, q y = 1 → (∀ x, p x = 1 → F.shift x * J.shift y = 0) → y = 1) :
    Bitransitive.Admissible (graph p q) (cocycle p q F J χ) (left G).range (right G).range := by
  apply graph_admissible p q sur _ (law_cocycle p q F J χ dual)
  intro y hy t
  apply sep y hy
  intro x hx
  have eq : (χ (F.shift x * J.scale (1 : G)⁻¹ * J.shift (y⁻¹)⁻¹)).toMul =
      (χ (F.shift 1 * J.scale (y⁻¹)⁻¹ * J.shift (1 : G)⁻¹)).toMul := t x hx
  apply inj
  simpa using congrArg Additive.ofMul eq

theorem character (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) [NeZero n] :
    ∃ χ : ZMod n →+ Additive kˣ, Function.Injective χ := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  let e := (hζ.isUnit_unit (NeZero.ne n)).zmodEquivZPowers
  exact ⟨(Subgroup.zpowers _).subtype.toAdditive.comp e.toAddMonoidHom,
    fun _ _ h => e.injective (Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul h)))⟩

end Affine
end CatLib.TwistedGradedVec.TwoFactors
