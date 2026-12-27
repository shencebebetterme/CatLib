/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:11:42 +08:00
-/
import CatLib.ModularFunctor.CyclicPresentation

/-! # Integral presentations and their normalized colour sums -/

open CatLib.ModularFunctor Matrix

noncomputable section

private def modGenerator (m : ℕ) : (Fin 1 → ℤ) →+ ZMod m :=
  AddMonoidHom.mk' (fun x => (x 0 : ZMod m)) (by intros; simp)

private theorem cyclic_presentation (m : ℕ) [NeZero m] :
    (diagonal (fun _ : Fin 1 => (m : ℤ))).Presents (modGenerator m) := by
  refine ⟨fun z => ⟨fun _ => z.val, ?_⟩, fun x => ?_⟩
  · change ((z.val : ℤ) : ZMod m) = z
    simp
  · change (x 0 : ZMod m) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨fun _ => v, ?_⟩
      ext i
      rw [Subsingleton.elim i 0, mulVec_diagonal, hv]
    · rintro ⟨v, rfl⟩
      exact ⟨v 0, by rw [mulVec_diagonal]⟩

-- The standard generator of the cyclic presentation has self-linking -1/m.
example (m : ℕ) [NeZero m] :
    let a : AddCommGroup.torsion (ZMod m) := ⟨1, isOfFinAddOrder_of_finite _⟩
    let A := diagonal fun _ : Fin 1 => (m : ℤ)
    ∃ l, A.PresentsLinkingPairing (modGenerator m) l ∧
      l a a = ((-1 / m : ℚ) : AddCircle (1 : ℚ)) := by
  intro a A
  obtain ⟨l, hl, _⟩ := (cyclic_presentation m).existsUnique_linkingPairing (isSymm_diagonal _)
  refine ⟨l, hl, ?_⟩
  have h : modGenerator m 1 = a := by change ((1 : ℤ) : ZMod m) = 1; simp
  rw [hl a a 1 1 1 m h h (by exact_mod_cast NeZero.ne m)
    (by ext; simp [mulVec_diagonal])]
  simp [dotProduct]

-- A hyperbolic block is unimodular, with neither diagonal entry a unit.
example (N : ℕ) [NeZero N] :
    linkingGaussSum N (linkingRoot N) !![(0 : ℤ), 1; 1, 0] = 1 := by
  have h := quadraticGaussSum_admissible (linkingRoot_isPrimitiveRoot N)
  obtain ⟨h₂, hN⟩ := quadraticGaussSum_periods h
  obtain ⟨hp, hn⟩ := quadraticGaussSum_ne_zero_of_admissible h
  refine linkingGaussSum_of_isUnit_det h₂ hN hp hn ?_ ?_
  · exact IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  · simp [det_fin_two]

-- Zero framing contributes one free generator and a factor of √N.
example (N : ℕ) [NeZero N] :
    CyclicSurgery.normalizedScalar (linkingRoot_isPrimitiveRoot N)
      (0 : Matrix (Fin 1) (Fin 1) ℤ) = (Real.sqrt N : ℂ) := by
  have h : (0 : Matrix (Fin 1) (Fin 1) ℤ).Presents (AddMonoidHom.id _) :=
    ⟨Function.surjective_id, fun x => by simp [eq_comm]⟩
  have he := CyclicSurgery.linkingGaussSum_of_presentation
    (linkingRoot_isPrimitiveRoot N) isSymm_zero h
  rw [linkingGaussSum_zero, Module.finrank_fin_fun, Fintype.card_fin, pow_one, pow_one] at he
  apply mul_left_cancel₀ (show (Real.sqrt N : ℂ) ≠ 0 from (CyclicSurgery.dimRoot N).ne_zero)
  rw [← he, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

-- The original primitive N-th root convention for N not congruent to two modulo four.
example {N d : ℕ} [NeZero N] (h : N % 4 ≠ 2) (hd : d.Coprime N)
    {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {φ : (Fin m → ℤ) →+ G} {ψ : (Fin n → ℤ) →+ H}
    {l : AddCommGroup.torsion G →+ AddCommGroup.torsion G →+ AddCircle (1 : ℚ)}
    {l' : AddCommGroup.torsion H →+ AddCommGroup.torsion H →+ AddCircle (1 : ℚ)}
    (hA : A.IsSymm) (hB : B.IsSymm) (hφ : A.Presents φ) (hψ : B.Presents ψ)
    (hl : A.PresentsLinkingPairing φ l) (hl' : B.PresentsLinkingPairing ψ l')
    (Φ : G ≃+ H) (hΦ : ∀ (a b : AddCommGroup.torsion G) (a' b' : AddCommGroup.torsion H),
      Φ a = a' → Φ b = b' → l' a' b' = l a b) :
    let q := Complex.exp (2 * Real.pi * Complex.I * (d / N))
    linkingGaussSum N q A = linkingGaussSum N q B :=
  linkingGaussSum_eq_of_isometry
    (Or.inl ⟨h, Complex.isPrimitiveRoot_exp_of_coprime d N (NeZero.ne _) hd⟩)
    hA hB hφ hψ hl hl' Φ hΦ

#print axioms CatLib.IntegralForm.exists_stable_diagonal_of_unimodular
#print axioms Matrix.exists_unimodular_congruent_of_isometry
#print axioms Matrix.Presents.natCard
#print axioms Matrix.Presents.existsUnique_linkingPairing
#print axioms Matrix.PresentsLinkingPairing.symm
#print axioms Matrix.PresentsLinkingPairing.nondegenerate
#print axioms Matrix.Presents.finrank_eq_nullity
#print axioms linkingGaussSum_eq_of_torsion
#print axioms linkingGaussSum_eq_of_isometry
#print axioms CyclicSurgery.linkingGaussSum_of_finite
#print axioms CyclicSurgery.normalizedScalar_eq_of_isometry
