/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.IntegralForm.StablePresentation
public import CatLib.ModularFunctor.LinkingGaussSum

/-! # Linking Gauss sums from the torsion pairing and free rank

A unimodular block has normalized sum one by stable diagonalization.
Splitting the radical leaves a nonsingular matrix whose discriminant
pairing is read from the presentation. An isometry of the torsion pairings
and equality of the free ranks therefore suffice.
-/

@[expose] public section
namespace CatLib.ModularFunctor
open Matrix IntegralForm
open scoped Matrix

variable {k : Type*} [Field k] {N : ℕ} [NeZero N] {q : k}
    (h₂ : q ^ (2 * N) = 1) (hN : q ^ (N * N) = 1)
    (hp : quadraticGaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    (hn : quadraticGaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}

include h₂ hN in
/-- A congruence may change the type indexing the matrix. -/
theorem linkingGaussSum_of_congruent (hA : A.IsSymm) (h : Congruent A B) :
    linkingGaussSum N q B = linkingGaussSum N q A := by
  obtain ⟨e, M, hM, he⟩ := h.exists_equiv
  exact linkingGaussSum_eq_of_congr h₂ hN e hA hM he

include hN in
private theorem ne_zero_of_period : q ≠ 0 := by
  apply IsUnit.ne_zero
  rw [← isUnit_pow_iff (mul_ne_zero (NeZero.ne N) (NeZero.ne N)), hN]
  exact isUnit_one

include h₂ hN hp hn

/-- Every symmetric unimodular integral matrix contributes the unit factor. -/
theorem linkingGaussSum_of_isUnit_det (hA : A.IsSymm) (hu : IsUnit A.det) :
    linkingGaussSum N q A = 1 := by
  have hq := ne_zero_of_period hN
  obtain ⟨m, d, d', P, hd, hd', hP, hPg⟩ := exists_stable_diagonal_of_unimodular hA hu
  have h := linkingGaussSum_of_congruent h₂ hN
    (hA.fromBlocks transpose_zero (isSymm_diagonal d)) (hPg ▸ Congruent.of_isUnit_det _ hP)
  rw [linkingGaussSum_fromBlocks hq, linkingGaussSum_diagonal hq hp hn hd',
    linkingGaussSum_diagonal hq hp hn hd, mul_one] at h
  exact h.symm

/-- Stabilization by arbitrary symmetric unimodular blocks preserves the sum. -/
theorem linkingGaussSum_of_unimodular_stabilization
    {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {U : Matrix μ μ ℤ} {W : Matrix ν ν ℤ} (hA : A.IsSymm) (hU : U.IsSymm) (hW : W.IsSymm)
    (hu : IsUnit U.det) (hw : IsUnit W.det)
    (h : Congruent (fromBlocks A 0 0 U) (fromBlocks B 0 0 W)) :
    linkingGaussSum N q A = linkingGaussSum N q B := by
  have hq := ne_zero_of_period hN
  have e := linkingGaussSum_of_congruent h₂ hN (hA.fromBlocks transpose_zero hU) h
  rw [linkingGaussSum_fromBlocks hq, linkingGaussSum_fromBlocks hq,
    linkingGaussSum_of_isUnit_det h₂ hN hp hn hU hu,
    linkingGaussSum_of_isUnit_det h₂ hN hp hn hW hw, mul_one, mul_one] at e
  exact e.symm

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {φ : (ι → ℤ) →+ G} {ψ : (κ → ℤ) →+ H}
    {l : AddCommGroup.torsion G →+ AddCommGroup.torsion G →+ AddCircle (1 : ℚ)}
    {l' : AddCommGroup.torsion H →+ AddCommGroup.torsion H →+ AddCircle (1 : ℚ)}

/-- The sum depends only on the free rank and the isometry class of the
linking pairing on the torsion subgroup. -/
theorem linkingGaussSum_eq_of_torsion (hA : A.IsSymm) (hB : B.IsSymm)
    (hφ : A.Presents φ) (hψ : B.Presents ψ)
    (hl : A.PresentsLinkingPairing φ l) (hl' : B.PresentsLinkingPairing ψ l')
    (hr : Module.finrank ℤ G = Module.finrank ℤ H)
    (F : AddCommGroup.torsion G ≃+ AddCommGroup.torsion H)
    (hF : ∀ a b, l' (F a) (F b) = l a b) :
    linkingGaussSum N q A = linkingGaussSum N q B := by
  obtain ⟨_, _, a, b, ha, hb, h⟩ := hl.stable_congruence hA hB hφ hψ hl' hr F hF
  exact linkingGaussSum_of_unimodular_stabilization h₂ hN hp hn hA
    (isSymm_diagonal a) (isSymm_diagonal b)
    (by rw [det_diagonal]; exact IsUnit.prod_iff.mpr fun i _ => ha i)
    (by rw [det_diagonal]; exact IsUnit.prod_iff.mpr fun i _ => hb i) h

/-- An isomorphism of presented groups preserving the torsion pairings suffices. -/
theorem linkingGaussSum_eq_of_presentedPairing (hA : A.IsSymm) (hB : B.IsSymm)
    (hφ : A.Presents φ) (hψ : B.Presents ψ)
    (hl : A.PresentsLinkingPairing φ l) (hl' : B.PresentsLinkingPairing ψ l')
    (Φ : G ≃+ H) (hΦ : ∀ (a b : AddCommGroup.torsion G) (a' b' : AddCommGroup.torsion H),
      Φ a = a' → Φ b = b' → l' a' b' = l a b) :
    linkingGaussSum N q A = linkingGaussSum N q B :=
  linkingGaussSum_eq_of_torsion h₂ hN hp hn hA hB hφ hψ hl hl'
    Φ.toIntLinearEquiv.finrank_eq
    ((Φ.addSubgroupMap _).trans (AddEquiv.addSubgroupCongr Φ.map_torsion))
    (fun a b => hΦ a b _ _ rfl rfl)

omit h₂ hN hp hn in
/-- At an admissible primitive root, nonvanishing of the normalizing factors
and both periods are automatic. -/
theorem linkingGaussSum_eq_of_isometry [CharZero k]
    (hq : (N % 4 ≠ 2 ∧ IsPrimitiveRoot q N) ∨ (Even N ∧ IsPrimitiveRoot q (2 * N)))
    (hA : A.IsSymm) (hB : B.IsSymm) (hφ : A.Presents φ) (hψ : B.Presents ψ)
    (hl : A.PresentsLinkingPairing φ l) (hl' : B.PresentsLinkingPairing ψ l')
    (Φ : G ≃+ H) (hΦ : ∀ (a b : AddCommGroup.torsion G) (a' b' : AddCommGroup.torsion H),
      Φ a = a' → Φ b = b' → l' a' b' = l a b) :
    linkingGaussSum N q A = linkingGaussSum N q B := by
  obtain ⟨h₂, hN⟩ := quadraticGaussSum_periods hq
  obtain ⟨hp, hn⟩ := quadraticGaussSum_ne_zero_of_admissible hq
  exact linkingGaussSum_eq_of_presentedPairing h₂ hN hp hn hA hB hφ hψ hl hl' Φ hΦ

end CatLib.ModularFunctor
