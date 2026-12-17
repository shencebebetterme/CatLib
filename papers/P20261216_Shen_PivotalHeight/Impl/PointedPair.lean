/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:33:58 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.RankFamily
public import papers.P20261216_Shen_PivotalHeight.Impl.Gluing
public import CatLib.FusionCategory.ModularHeight.IsingPairMatch
public import CatLib.FusionCategory.ModularHeight.IsingPairWeights
public import CatLib.FusionCategory.ModularHeight.IsingPairReverse
public import CatLib.FusionCategory.Center.PivotalChargeUniqueness
public import CatLib.FusionCategory.Witt.Product

/-! # Gluing the four cyclic branches to the two Ising extensions

The braiding identifies the even labels. The two odd labels have identical
carriers, so either choice of the braid-reversing equivalence gives the
same table of weights and block twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight CyclicMetric
open ModularHeight.IsingExtension
open Ising (ζ)
attribute [local instance] Abelian.hasFiniteBiproducts CyclicMetric.braidedFusion
  CyclicMetric.commutative CyclicMetric.localFusion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 4096

variable (N : ℕ) [NeZero N] {X Y : Witt.Model ℂ}

theorem four_twist_sign (i : Fin 4) :
    ambientTwist (-(ζ ^ 2)) i * (fourTwist i)⁻¹ = (-1 : ℂ)^i.val := by
  have nz : ζ ≠ 0 := Complex.exp_ne_zero _
  fin_cases i <;> simp [ambientTwist, fourTwist, nz]
  ring

theorem equal_row {W : Fin 4 → X.C} (odd : W 1 = W 3)
    (i j : Fin 4) (h : fourTwist j = fourTwist i) : W j = W i := by
  have q₁ := twist_not_one
  have q₂ := twist_not_neg
  have q₃ : (1 : ℂ) ≠ -1 := by norm_num
  fin_cases i <;> fin_cases j <;> simp [fourTwist] at h ⊢ <;> grind

theorem cyclic_gluing_of_rows {W : Fin 4 → X.C} (T : IsingRows X W)
    (triv : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))
    (r : RibbonStructure X.C) (odd : W 1 = W 3)
    (w : ∀ i, Module.finrank ℂ (W i ⟶ W i) = Blocks.weight i)
    (t : ∀ i, r.θ.hom.app (W i) = ambientTwist (-(ζ ^ 2)) i • 𝟙 (W i)) :
    Nonempty (CyclicGluing N) := by
  let p := X.tensorProduct (model N)
  obtain ⟨D⟩ := T.duality_exists N
  let B := Blocks.ofGluing p triv T.H.X T.hH (regular N).X (connected N)
    (numbering N) D r (ribbon N)
  have rows (i : Fin 4) : Nonempty ((T.partner N D i).obj.A ≅ W i) := by
    obtain ⟨j,h,e⟩ := T.partner_iso N D i
    rw [equal_row odd i j h] at e
    exact e
  refine ⟨B,?_,?_⟩
  · intro i
    exact (Linear.homCongr ℂ (rows i).some (rows i).some).finrank_eq.trans (w i)
  · intro i
    have h := Blocks.ofGluing_twist p triv T.H.X T.hH (regular N).X (connected N)
      (numbering N) D r (ribbon N) i (twist_iso (rows i).some (t i)) (cyclic_twist N i)
    rw [four_twist_sign] at h
    exact h

/-- The two fixed factors of Section 10.5 after the two condensations. -/
structure LinZhengRows where
  X : Witt.Model ℂ
  W : Fin 4 → X.C
  T : IsingRows X W
  triv : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C)
  r : RibbonStructure X.C
  odd : W 1 = W 3
  weight : ∀ i, Module.finrank ℂ (W i ⟶ W i) = Blocks.weight i
  twist : ∀ i, r.θ.hom.app (W i) = ambientTwist (-(ζ ^ 2)) i • 𝟙 (W i)

/-- The standard and third-power Galois extensions give the two factors
of the cyclic gluing, with the standard factor in reverse braiding. -/
def LinZhengRows.ofPair (x : IsingExtension X (ζ^15) (ζ^7))
    (y : IsingExtension Y (ζ^5) (ζ^5))
    (hx : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))
    (hy : ∀ V : Y.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ Y.C)) :
    LinZhengRows := by
  have nz : ζ ^ 5 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  let z := y.reverse nz nz
  let p := X.tensorProduct Y.reverse
  have spin : ζ ^ 7 * (ζ ^ 5)⁻¹ = ζ ^ 2 := by
    rw [show 7 = 2+5 from rfl, pow_add, mul_inv_cancel_right₀ nz]
  have phase : ζ ^ 15 * (ζ ^ 5)⁻¹ = -(ζ ^ 2) := by
    rw [show 15 = 8+7 from rfl, pow_add, Ising.ζ_pow_eight, mul_assoc, spin, neg_one_mul]
  refine ⟨_, _, (x.pairRows z p spin), (p.trivial_invertibles hx hy),
    (p.ribbon x.r z.r), rfl, (x.weights z p), ?_⟩
  intro i
  have h := x.twists z p i
  rw [phase] at h
  exact h

theorem LinZhengRows.cyclic (L : LinZhengRows) : Nonempty (CyclicGluing N) :=
  cyclic_gluing_of_rows N L.T L.triv L.r L.odd L.weight L.twist

end CatLib.PivotalHeight
