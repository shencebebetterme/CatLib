/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:10:32 +08:00
-/
module

public import CatLib.ModularFunctor.CyclicSurgery
public import CatLib.ModularFunctor.PresentedGaussSum
public import CatLib.LinearAlgebra.IntegralForm.Inertia

/-! # Cyclic surgery scalars of isometric presentations

After normalizing the empty matrix to have value one, the difference
between the categorical scalar and the linking Gauss sum is controlled
by the free rank. Thus the scalar itself is a function of the presented
group and the torsion pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.CyclicSurgery
open CategoryTheory AbelianThreeCocycle FusionCenter Matrix

variable {N : ℕ} [NeZero N] {q : ℂ}
    (hq : IsPrimitiveRoot q (if Odd N then N else 2 * N))
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {φ : (ι → ℤ) →+ G} {ψ : (κ → ℤ) →+ H}

local notation "R" => RibbonModel.ribbon (cocycle hq)

/-- The categorical scalar at the normalization with value one on the empty matrix. -/
def normalizedScalar (A : Matrix ι ι ℤ) : ℂ :=
  letI := Fintype.ofEquiv _ (labels hq)
  let a := surgeryAnomaly ℂ R (RibbonModel.isModular _ (metric hq)) (dimRoot N)
  (Real.sqrt N : ℂ) * surgeryScalar (dimRoot N) a (Fintype.card ι)
    (-(A.map (Int.cast : ℤ → ℝ)).signature) (pointedColourSum ℂ R A)

/-- The correction is one factor of `√N` per free generator. -/
theorem linkingGaussSum_of_presentation (ha : A.IsSymm) (h : A.Presents φ) :
    linkingGaussSum N q A =
      (Real.sqrt N : ℂ) ^ Module.finrank ℤ G * normalizedScalar hq A := by
  rw [h.finrank_eq_nullity ha]
  exact linkingGaussSum_eq_pointedColourSum hq ha

/-- Finite presentations in the sense of a finite presented group need no correction. -/
theorem linkingGaussSum_of_finite [Finite G] (ha : A.IsSymm) (h : A.Presents φ) :
    linkingGaussSum N q A = normalizedScalar hq A := by
  have hr := posInertia_add_negInertia_map_intCast_of_det_ne_zero ha
    (h.det_ne_zero_iff_finite.mpr inferInstance)
  rw [linkingGaussSum_of_presentation hq ha h, h.finrank_eq_nullity ha,
    Nat.sub_sub, hr, Nat.sub_self, pow_zero, one_mul]

/-- An isometry of the presented groups preserves the normalized categorical
sum over simple colours, for singular and nonsingular matrices alike. -/
theorem normalizedScalar_eq_of_isometry
    {l : AddCommGroup.torsion G →+ AddCommGroup.torsion G →+ AddCircle (1 : ℚ)}
    {l' : AddCommGroup.torsion H →+ AddCommGroup.torsion H →+ AddCircle (1 : ℚ)}
    (hA : A.IsSymm) (hB : B.IsSymm) (hφ : A.Presents φ) (hψ : B.Presents ψ)
    (hl : A.PresentsLinkingPairing φ l) (hl' : B.PresentsLinkingPairing ψ l')
    (Φ : G ≃+ H) (hΦ : ∀ (a b : AddCommGroup.torsion G) (a' b' : AddCommGroup.torsion H),
      Φ a = a' → Φ b = b' → l' a' b' = l a b) :
    normalizedScalar hq A = normalizedScalar hq B := by
  have eq := linkingGaussSum_eq_of_isometry (quadraticGaussSum_admissible hq)
    hA hB hφ hψ hl hl' Φ hΦ
  rw [linkingGaussSum_of_presentation hq hA hφ, linkingGaussSum_of_presentation hq hB hψ,
    Φ.toIntLinearEquiv.finrank_eq] at eq
  exact mul_left_cancel₀ (pow_ne_zero _ (show (Real.sqrt N : ℂ) ≠ 0 from (dimRoot N).ne_zero)) eq

end CatLib.ModularFunctor.CyclicSurgery
