/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:28:59 +08:00
-/
module

public import CatLib.ModularFunctor.HeegaardBound
public import CatLib.ModularFunctor.HandleVacuumLine
public import CatLib.FusionCategory.Unitarity.Spherical.Coefficient

/-! # Unitary gluing on the algebraic surface blocks

The handlebody vector is nonzero but need not have length one. Normalize
the coefficient by the squared length of that vector. Equality in the
genus bound means that gluing preserves the vacuum line.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory MonoidalCategory FusionCategory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (U : MonoidalUnitaryStructure C)
local instance : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
local notation "H" => handleObject (C := C) ℂ
local notation "V" => handleVacuum (C := C) ℂ
local notation "B" => surfaceObject (C := C) ℂ
local notation "u" => handlebodyState (C := C) ℂ

/-- Glue a transported handlebody state `w` against the vacuum of the same genus. -/
def heegaardValue (s : ℝ) (g : ℕ) (w : 𝟙_ C ⟶ B g []) : ℂ :=
  heegaardScalar s g (U.homCoefficient (u g) w)

/-- Adding a handle whose one-handle coefficient is the three-sphere
scalar does not change the result of gluing. -/
theorem heegaardValue_stabilize {s : ℝ} (hs : 0 < s) (g : ℕ)
    {a : 𝟙_ C ⟶ H} (ha : U.homCoefficient V a = s) (w : 𝟙_ C ⟶ B g []) :
    heegaardValue U s (g + 1) ((λ_ _).inv ≫ (a ⊗ₘ w)) = heegaardValue U s g w := by
  refine (congrArg (heegaardScalar s (g + 1))
    (U.homCoefficient_tensorHom V a (u g) w)).trans ?_
  rw [ha, heegaardScalar.stabilize hs]
  rfl

variable (hU : U.IsPositiveDefinite)
include hU

/-- Identity gluing attains the bound in every genus. -/
theorem heegaardValue_double (s : ℝ) (g : ℕ) :
    heegaardValue U s g (u g) = (s : ℂ) ^ (1 - (g : ℤ)) := by
  rw [heegaardValue, U.homCoefficient_self hU (handlebodyState_ne_zero ℂ g),
    heegaardScalar, mul_one, inv_zpow, ← zpow_neg, neg_sub]

/-- A gluing preserving the length of the vacuum satisfies the sharp bound. -/
theorem heegaardValue_bound {s : ℝ} (hs : 0 < s) (g : ℕ) {w : 𝟙_ C ⟶ B g []}
    (hw : U.homInner w w = U.homInner (u g) (u g)) :
    ‖heegaardValue U s g w‖ ≤ s ^ (1 - (g : ℤ)) ∧
    (‖heegaardValue U s g w‖ = s ^ (1 - (g : ℤ)) ↔
      ∃ c : ℂ, c ≠ 0 ∧ w = c • u g) := by
  obtain ⟨hn, he⟩ := U.norm_homCoefficient hU (handlebodyState_ne_zero ℂ g) hw
  exact ⟨heegaardScalar.norm_le hs g hn, (heegaardScalar.norm_eq_iff hs g _).trans he⟩

/-- In particular, the bound applies to a unitary morphism of the handle power. -/
theorem heegaardValue_unitary {s : ℝ} (hs : 0 < s) (g : ℕ) {T : B g [] ⟶ B g []}
    (hT : U.IsUnitaryHom T) :
    ‖heegaardValue U s g (u g ≫ T)‖ ≤ s ^ (1 - (g : ℤ)) :=
  (heegaardValue_bound U hU hs g (U.homInner_comp_unitary _ _ hT)).1

end CatLib.ModularFunctor
