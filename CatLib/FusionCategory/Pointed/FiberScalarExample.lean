/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:33:55 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.FiberAction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite

/-! # A regular bimodule for which the printed scalar is not the operator multiplier -/

@[expose] public section
noncomputable section
namespace CatLib.Natale.Cyclic
open CategoryTheory MonoidalCategory Multiplicative TwistedGradedVec
open TwistedGradedVec.SubgroupDatum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
abbrev G := Multiplicative (ZMod 3)
def a : G := ofAdd 1

variable {k : Type} [Field k] (r : kˣ)

def ψ (x y : G) := if x = a ∧ y = a then r else 1
def ω := associatorCoboundary (fun x y => (ψ r x y)⁻¹)
theorem cocycle : IsAssociatorCocycle (ω r) := associatorCoboundary_isCocycle _

theorem normalized : IsNormalizedAssociator (ω r) := by
  constructor <;> intro x y <;>
    simp [ω, associatorCoboundary, ψ, show (1 : G) ≠ a by decide]

def datum : SubgroupDatum (cocycle r) where
  H := ⊤
  ψ x y := ψ r x y
  law x y z := by
    simp only [ω, associatorCoboundary, Subgroup.coe_mul]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel

local notation "P" => datum r
local notation "K" => stabilizer (P) (P) 1
def gen : K := ⟨a, ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩⟩

theorem direct : scalar (P) (P) 1 (gen r) (gen r) = 1 := by
  change ψ r a a / (conjugationCochain (ω r) 1 a a *
    ψ r (rightConjugation 1 a) (rightConjugation 1 a)) = 1
  simp [conjugationCochain, (normalized r).left, (normalized r).middle, (normalized r).right]

theorem printed_value : printedMultiplier (P) (P) 1 (gen r) (gen r) = r⁻¹ := by
  rw [printed_comparison _ _ _ (normalized r), direct, one_mul]
  let w := fun x y z => (ω r x y z)⁻¹
  change correction w 1 a * correction w 1 a / correction w 1 (a*a) = _
  simp +decide [w, correction, printedScalar, inverseScalar, ω, associatorCoboundary, ψ]

local notation "M" => Bimod.regular (SubgroupDatum.alg (P))
def v : fiber (M) 1 := basis (P) 1
theorem v_ne : v r ≠ 0 := by
  intro z
  exact one_ne_zero (α := k) (congrFun z ⟨Subgroup.mem_top _⟩)

/-- The displayed equality for π(x)π(y) fails even on the regular algebra. -/
theorem printed_failure (hr : r ≠ 1) :
    operator (M) 1 (gen r) (operator (M) 1 (gen r) (v r)) ≠
      (printedMultiplier (P) (P) 1 (gen r) (gen r) : k) •
        operator (M) 1 (gen r * gen r) (v r) := by
  rw [operator_mul, direct, printed_value]
  intro e
  have nz : operator (M) 1 (gen r * gen r) (v r) ≠ 0 := by
    rw [ne_eq, EmbeddingLike.map_eq_zero_iff]
    exact v_ne r
  exact hr (inv_eq_one.mp (Units.ext (smul_left_injective k nz e.symm)))


/-- In particular, take the sign cochain over the field of the paper. -/
theorem sign_failure (k : Type) [Field k] [CharZero k] :
    let r : kˣ := -1
    scalar (datum r) (datum r) 1 (gen r) (gen r) = 1 ∧
    printedMultiplier (datum r) (datum r) 1 (gen r) (gen r) = -1 ∧
    operator (Bimod.regular (datum r).alg) 1 (gen r)
        (operator (Bimod.regular (datum r).alg) 1 (gen r) (v r)) ≠
      (-1 : k) • operator (Bimod.regular (datum r).alg) 1 (gen r * gen r) (v r) := by
  intro u
  have w : printedMultiplier (datum u) (datum u) 1 (gen u) (gen u) = -1 := by
    rw [printed_value]; simp [u]
  refine ⟨direct u, w, ?_⟩
  have ne : u ≠ 1 := by
    intro z
    have eq : (-1 : k) = 1 := congrArg Units.val z
    apply ((Nat.cast_ne_zero (R := k)).mpr (by decide : (2 : ℕ) ≠ 0))
    rw [Nat.cast_ofNat, one_add_one_eq_two.symm, ← neg_eq_iff_add_eq_zero]
    exact eq
  have e := printed_failure u ne
  rw [w] at e
  exact e

end CatLib.Natale.Cyclic
