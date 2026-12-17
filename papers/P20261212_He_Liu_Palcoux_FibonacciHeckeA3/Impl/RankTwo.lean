/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles

/-! # The rank-two algebra criteria in Propositions 2.1 and 4.1

The proofs use only the simple dimensions. Both lists have second moments
`84, 132, 216`. When the acting simple has dimension `1 + 3φ`, the integrality
of internal ends excludes the off-diagonal multiplicities one and two.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory GoldenRatio
open scoped goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

private theorem criterion {r : Row} {e : Fin r.rank ≃ SimpleClass C} (h : r.Realizes e)
    (p : Fin r.rank) (hx : r.dim p = φ ∨ r.dim p = 1 + 3 * φ)
    (hp : r.b p = 1 ∨ r.b p = 3) :
    (HasRankTwoModule C ↔ HasAlgebra e r.a) ∧
    ∀ A : Mon C, IsSeparableAlgebraObject A.X → Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 →
      HasMultiplicities e r.a A.X → Nat.card (SimpleClass (RightModules A.X)) = 2 := by
  have base : ∑ i, (r.a i : ℝ) * fusionFPDim ℂ (e i).rep = (84 : ℕ) + (132 : ℕ) * φ := by
    simp_rw [show ∀ i, fusionFPDim ℂ (e i).rep = r.dim i from h]
    simpa using r.weighted_sum
  have total : fusionGlobalFPDim (C := C) ℂ = (1 + φ ^ 2) * ((84 : ℕ) + (132 : ℕ) * φ) := by
    rw [fusionGlobalFPDim_numbering ℂ e]
    simp_rw [show ∀ i, fusionFPDim ℂ (e i).rep = r.dim i from h]
    simpa using r.sum_squares
  have bound (t : ℕ) (ht : 0 < t) (dvd : r.b p ^ 2 ∣ (84 + 2 * 132) * t ^ 2) :
      r.b p ≤ t := by
    rcases hp with hb | hb
    · omega
    · rw [hb] at dvd ⊢
      by_contra! lt
      interval_cases t <;> norm_num at dvd
  rw [← h] at hx
  exact ⟨rank_two_iff e r.a r.b h p hx (by omega) base total bound,
    rank_of_algebra e r.a r.b h p (by omega) base total bound⟩

section Hecke

variable (e : Fin 24 ≃ SimpleClass C)
  (dims : ∀ i, fusionFPDim ℂ (e i).rep = φ ^ (Actions.word i).length)

include dims in
private theorem hecke_criterion :
    (HasRankTwoModule C ↔ HasAlgebra e Row.r24.a) ∧
    ∀ A : Mon C, IsSeparableAlgebraObject A.X → Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 →
      HasMultiplicities e Row.r24.a A.X → Nat.card (SimpleClass (RightModules A.X)) = 2 := by
  have h : Row.r24.Realizes e := fun i => (dims i).trans (Row.hecke_dim i).symm
  exact criterion h (1 : Fin 24) (Or.inl (by rw [Row.hecke_dim]; change φ ^ 1 = φ; ring)) (by decide)

include dims in
/-- Proposition 2.1, the algebra criterion. The constant coefficients are
`1, 0, 1, 1, 2, 3, 5` grouped by the seven Coxeter lengths. -/
theorem proposition2_1_algebra :
    HasRankTwoModule C ↔ HasAlgebra e Row.r24.a := (hecke_criterion e dims).1

include dims in
/-- Every connected separable multiplication on the specified object
has a category of right modules with exactly two simple classes. -/
theorem proposition2_1_rank (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1) (obj : HasMultiplicities e Row.r24.a A.X) :
    Nat.card (SimpleClass (RightModules A.X)) = 2 :=
  (hecke_criterion e dims).2 A sep conn obj

end Hecke

section Exceptional

variable (e : Fin 7 ≃ SimpleClass C) (dims : Row.r2.Realizes e)

include dims in
private theorem exceptional_criterion :
    (HasRankTwoModule C ↔ HasAlgebra e Row.r2.a) ∧
    ∀ A : Mon C, IsSeparableAlgebraObject A.X → Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 →
      HasMultiplicities e Row.r2.a A.X → Nat.card (SimpleClass (RightModules A.X)) = 2 := by
  apply criterion dims (1 : Fin 7) _ (by decide)
  right
  change ((1 : ℕ) : ℝ) + (3 : ℕ) * φ = _
  norm_num

include dims in
/-- Proposition 4.1, the rank-two criterion for the exceptional list (1).
The algebra object has multiplicities `(1,1,1,2,2,3,8)`. -/
theorem proposition4_1_algebra :
    HasRankTwoModule C ↔ HasAlgebra e Row.r2.a := (exceptional_criterion e dims).1

include dims in
/-- Proposition 4.1, the rank assertion for each multiplication on `B`. -/
theorem proposition4_1_rank (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1) (obj : HasMultiplicities e Row.r2.a A.X) :
    Nat.card (SimpleClass (RightModules A.X)) = 2 :=
  (exceptional_criterion e dims).2 A sep conn obj

end Exceptional

end CatLib.MoritaClassification
