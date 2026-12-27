/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:39:09 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Extract

/-! # Distinguishing rows of an associator

The invertibility of the associator makes different admissible rows
nonproportional. One can read this off directly by applying the inverse
associator and contracting onto a single left path.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory CatLib.FusionChannels
namespace CatLib.FusionMultiplicity.Rules

variable {I k : Type z} [Fintype I] [DecidableEq I] [Field k] (N : Rules I Unit)
local notation "L" => GradedVec.line k

/-- The left path coordinate dual to `((a ⊗ b → x) ⊗ c → d)`. -/
def leftCoord (a b c d x : I) : Fiber (N.tensor (N.tensor (L a) (L b)) (L c)) d →ₗ[k] k :=
  N.contract x c d (N.contract a b x (lineCoord a) (lineCoord b)) (lineCoord c)

theorem leftCoord_vector {a b c d x : I} (hx : N.allows a b x ()) (hd : N.allows x c d ())
    (z : I) : N.leftCoord a b c d x (N.leftVector (k := k) a b c d z) =
      if z = x then 1 else 0 := by
  by_cases h : z = x
  · subst z
    simp [leftCoord, leftVector, N.contract_pure hd, N.contract_pure hx]
  · by_cases hz : N.allows z c d ()
    · simp [leftCoord, leftVector, contract, atDegree, h, hz]
    · simp [leftVector, pure, hz, h]

namespace Associativity
variable {N} (D : N.Associativity k)

/-- A nonempty row with a unique admissible right path has a nonzero entry there. -/
theorem symbol_ne_zero_of_unique {a b c d x y : I} (hx : N.allows a b x ()) (hd : N.allows x c d ())
    (hy : ∀ z, N.allows b c z () → N.allows a z d () → z = y) :
    D.symbol a b c d x y ≠ 0 := by
  obtain ⟨z, hz⟩ := D.row hx hd
  obtain ⟨_, _, h₁, h₂⟩ := D.supported hz
  rwa [← hy z h₁ h₂]

/-- When the long path in the pentagon permits only one middle label,
the associator equation is a product identity. -/
theorem symbol_pentagon_single (a b c d e x p z t u : I)
    (hz : N.allows c d z ()) (ht : N.allows b z t ()) (he : N.allows a t e ())
    (only : ∀ y, N.allows b c y () → N.allows a y p () → N.allows y d t () → y = u) :
    D.symbol a b c p x u * D.symbol a u d e p t * D.symbol b c d t u z =
      D.symbol x c d e p z * D.symbol a b z e x t := by
  rw [← D.symbol_pentagon a b c d e x p z t hz ht he, Finset.sum_eq_single u]
  · intro y _ hn
    by_contra h
    obtain ⟨_, _, h₁, h₂⟩ := D.supported (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    exact hn (only y h₁ h₂ (D.supported (right_ne_zero_of_mul h)).2.1)
  · simp

/-- If `s F[x,y] = t F[z,y]` for every `y` and `s ≠ 0`, an admissible
left path `x` must coincide with `z`. -/
theorem eq_of_proportional_rows {a b c d x z : I} (hx : N.allows a b x ()) (hd : N.allows x c d ())
    {s t : k} (hs : s ≠ 0) (h : ∀ y, s * D.symbol a b c d x y = t * D.symbol a b c d z y) :
    x = z := by
  have eq :
      s • component (D.iso (L a) (L b) (L c)).hom d (N.leftVector a b c d x) =
      t • component (D.iso (L a) (L b) (L c)).hom d (N.leftVector a b c d z) := by
    simp only [D.on_lines, Finset.smul_sum, smul_smul, h]
  have inv (j : I) := congrArg (fun f => component f d (N.leftVector (k := k) a b c d j))
    (D.iso (L a) (L b) (L c)).hom_inv_id
  simp only [component_comp, component_id] at inv
  have res := congrArg (component (D.iso (L a) (L b) (L c)).inv d) eq
  rw [map_smul, map_smul, inv, inv] at res
  by_contra hn
  have test := congrArg (N.leftCoord a b c d x) res
  simp [N.leftCoord_vector hx hd, Ne.symm hn, hs] at test

end Associativity
end CatLib.FusionMultiplicity.Rules
