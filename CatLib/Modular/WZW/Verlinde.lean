/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:57:20 +08:00
-/
module

public import CatLib.Modular.WZW.Reduction

/-! # Verlinde coefficients of the WZW character algebra

Pointwise multiplication in the character basis has structure constants
given by the Verlinde sum. Affine reduction computes the same coefficients
from a decomposition of the classical character product. These results
are over `ℂ`. Positivity and integrality of the coefficients are additional
properties of a fusion realization.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open Module LieTheory.Affine
open scoped Classical
variable (t : DynkinType) (k : ℕ)

/-- The inverse character transform multiplies by the vacuum row before
applying the conjugate transpose of the Kac–Peterson matrix. -/
theorem characterBasis_repr (f : Weight t k → ℂ) (c : Weight t k) :
    (t.characterBasis k).repr f c =
      ∑ x, f x * t.normalizedS k (Weight.vacuum t k) x * star (t.normalizedS k c x) := by
  apply (t.characterBasis k).repr_apply_eq (fun g i =>
    ∑ x, g x * t.normalizedS k (Weight.vacuum t k) x * star (t.normalizedS k i x))
  · intro g h
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · intro z g
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · intro a
    funext i
    simp only [characterBasis_apply, character_alcove,
      div_mul_cancel₀ _ (t.normalizedS_vacuum_ne_zero k _), Finsupp.single_apply]
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp
      (t.normalizedS_unitary k)) a) i
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h

/-- The structure constants of the normalized character basis. -/
def verlinde (a b c : Weight t k) : ℂ :=
  (t.characterBasis k).repr (t.characterBasis k a * t.characterBasis k b) c

/-- The Verlinde formula follows from Fourier orthogonality. -/
theorem verlinde_eq (a b c : Weight t k) :
    t.verlinde k a b c =
      ∑ x, t.normalizedS k a x * t.normalizedS k b x * star (t.normalizedS k c x) /
        t.normalizedS k (Weight.vacuum t k) x := by
  rw [verlinde, characterBasis_repr]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.mul_apply, characterBasis_apply, characterBasis_apply, character_alcove, character_alcove]
  field_simp [t.normalizedS_vacuum_ne_zero k x]

/-- Recover a product of character rows from its expansion in that basis. -/
theorem verlinde_mul (a b : Weight t k) :
    ∑ c, t.verlinde k a b c • t.characterBasis k c =
      t.characterBasis k a * t.characterBasis k b :=
  (t.characterBasis k).sum_repr _

theorem verlinde_comm (a b c : Weight t k) : t.verlinde k a b c = t.verlinde k b a c := by
  rw [verlinde, verlinde, mul_comm]

@[simp] theorem verlinde_vacuum (a b : Weight t k) :
    t.verlinde k (Weight.vacuum t k) a b = if a = b then 1 else 0 := by
  have unit : t.characterBasis k (Weight.vacuum t k) = 1 := by
    rw [t.characterBasis_apply, t.character_vacuum]
  rw [verlinde, unit, one_mul, Basis.repr_self_apply]

/-- Dimension is a character for these structure constants. -/
theorem verlinde_qdim (a b : Weight t k) :
    ∑ c, t.verlinde k a b c * (c.qdim : ℂ) = (a.qdim : ℂ) * (b.qdim : ℂ) := by
  have h := congrFun (t.verlinde_mul k a b) (Weight.vacuum t k)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    characterBasis_apply, character_qdim] using h

/-- Associativity written entirely in the structure constants. -/
theorem verlinde_assoc (a b c d : Weight t k) :
    ∑ x, t.verlinde k a b x * t.verlinde k x c d =
      ∑ x, t.verlinde k b c x * t.verlinde k a x d := by
  let B := t.characterBasis k
  have e : (∑ x, t.verlinde k a b x • B x) * B c =
      B a * (∑ x, t.verlinde k b c x • B x) := by
    dsimp only [B]
    rw [verlinde_mul, verlinde_mul, mul_assoc]
  have h := congrArg (B.coord d) e
  simpa only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, Basis.coord_apply, smul_eq_mul, verlinde, B] using h

/-! ## Duality of the normalized rows -/

/-- Charge conjugation is ordinary complex conjugation on rows. -/
theorem normalizedS_charge (a b : Weight t k) :
    t.normalizedS k (t.charge k a) b = star (t.normalizedS k a b) := by
  have e : (t.charge k).permMatrix ℂ * star (t.normalizedS k) = t.normalizedS k := by
    rw [← t.normalizedS_square, pow_two, Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff.mp (t.normalizedS_unitary k), Matrix.mul_one]
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul] at e
  have h := congrFun (congrFun e (t.charge k a)) b
  simpa only [Matrix.submatrix_apply, id_eq, charge_charge, Matrix.star_apply,
    t.normalizedS_symmetric k b a] using h.symm

/-- The vacuum row equals the quantum dimensions scaled by its first entry. -/
theorem normalizedS_vacuum_qdim (a : Weight t k) :
    t.normalizedS k (Weight.vacuum t k) a =
      (a.qdim : ℂ) * t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) := by
  rw [t.normalizedS_symmetric k _ a]
  exact (div_eq_iff (t.normalizedS_vacuum_ne_zero k _)).mp (t.normalizedS_qdim k a)

/-- The vacuum row is proportional to a real vector, hence conjugation
preserves its line. Independence of the rows forces the label to be fixed. -/
@[simp] theorem charge_vacuum : t.charge k (Weight.vacuum t k) = Weight.vacuum t k := by
  let u := Weight.vacuum t k
  let c := t.charge k u
  let B := t.characterBasis k
  have e : B c = (c.qdim : ℂ) • B u := by
    funext x
    dsimp only [B]
    rw [t.characterBasis_apply, t.characterBasis_apply, t.character_vacuum,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, t.character_alcove]
    apply (div_eq_iff (t.normalizedS_vacuum_ne_zero k x)).mpr
    rw [t.normalizedS_charge k u x, t.normalizedS_vacuum_qdim k x,
      star_mul', show star (x.qdim : ℂ) = (x.qdim : ℂ) from Complex.conj_ofReal _,
      ← t.normalizedS_charge k u u, t.normalizedS_symmetric k c u, t.normalizedS_vacuum_qdim k c]
    ring
  change c = u
  by_contra h
  have r := congrArg (B.coord c) e
  rw [map_smul, Basis.coord_apply, Basis.coord_apply, Basis.repr_self_apply,
    Basis.repr_self_apply, ite_eq_left rfl, ite_eq_right (Ne.symm h), smul_zero] at r
  exact one_ne_zero r

@[simp] theorem normalizedS_vacuum_real (a : Weight t k) :
    star (t.normalizedS k (Weight.vacuum t k) a) = t.normalizedS k (Weight.vacuum t k) a := by
  rw [← t.normalizedS_charge, t.charge_vacuum]

@[simp] theorem qdim_charge (a : Weight t k) : (t.charge k a).qdim = a.qdim := by
  apply Complex.ofReal_injective
  rw [← t.normalizedS_qdim, ← t.normalizedS_qdim, t.normalizedS_charge,
    t.normalizedS_symmetric k a (Weight.vacuum t k), t.normalizedS_vacuum_real]

/-- The coefficient of the vacuum is the integral Kronecker pairing
of a simple with the dual of the other simple. -/
theorem verlinde_unit (a b : Weight t k) :
    t.verlinde k a b (Weight.vacuum t k) = if t.charge k a = b then 1 else 0 := by
  rw [t.verlinde_eq]
  have h := congrFun (congrFun (t.normalizedS_square k) a) b
  rw [pow_two, Matrix.mul_apply] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [t.normalizedS_vacuum_real, mul_div_cancel_right₀ _ (t.normalizedS_vacuum_ne_zero k x),
      t.normalizedS_symmetric k b x]
  · simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply]

/-- Frobenius reciprocity for the complex structure constants. -/
theorem verlinde_duality (a b c : Weight t k) :
    t.verlinde k a b c = t.verlinde k a (t.charge k c) (t.charge k b) := by
  rw [t.verlinde_eq, t.verlinde_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [t.normalizedS_charge, t.normalizedS_charge, star_star, mul_right_comm]

/-- Simultaneously conjugating all labels preserves the coefficients. -/
theorem verlinde_charge (a b c : Weight t k) :
    t.verlinde k (t.charge k a) (t.charge k b) (t.charge k c) = t.verlinde k a b c := by
  rw [t.verlinde_eq, t.verlinde_eq]
  refine Fintype.sum_equiv (t.charge k) _ _ fun x => ?_
  rw [t.normalizedS_symmetric k a (t.charge k x), t.normalizedS_symmetric k b (t.charge k x),
    t.normalizedS_symmetric k c (t.charge k x),
    t.normalizedS_symmetric k (Weight.vacuum t k) (t.charge k x)]
  simp only [normalizedS_charge, t.normalizedS_symmetric k x a, t.normalizedS_symmetric k x b,
    t.normalizedS_symmetric k x c, t.normalizedS_symmetric k x (Weight.vacuum t k),
    normalizedS_vacuum_real]

/-- Although the Fourier transform is complex, every multiplication
coefficient in the normalized character basis is real. -/
@[simp] theorem verlinde_real (a b c : Weight t k) :
    star (t.verlinde k a b c) = t.verlinde k a b c := by
  calc
    _ = t.verlinde k (t.charge k a) (t.charge k b) (t.charge k c) := by
      rw [t.verlinde_eq, t.verlinde_eq]
      simp only [star_sum, star_div₀, star_mul', normalizedS_charge, normalizedS_vacuum_real]
    _ = _ := t.verlinde_charge k a b c

/-! ## Affine folding of a classical decomposition -/

/-- Coordinates of any dominant character are the signed affine reduction
of the corresponding formal basis vector. -/
theorem character_repr (a : Fin t.rank → ℕ) :
    (t.characterBasis k).repr (t.character k a) =
      t.foldWeights k (Finsupp.single a 1) := by
  rw [characterBasis, Basis.map_repr, LinearEquiv.trans_apply, foldWeights_single]
  exact congrArg (t.alternantBasis k).repr ((t.divideVacuum k).symm_apply_apply
    (t.alternant k a))

/-- The reduction coefficient is a sum of signs. Uniqueness of the
alcove representative ensures at most one nonzero term. -/
theorem foldWeights_entry (a : Fin t.rank → ℕ) (c : Weight t k) :
    t.foldWeights k (Finsupp.single a 1) c =
      ∑ w : t.WeylGroup,
        if t.affineRelated k w a c.val then sign (t.rootPairing ℝ) w else 0 := by
  by_cases h : ∃ w, t.affineRelated k w a c.val
  · obtain ⟨w,hw⟩ := h
    rw [t.foldWeights_regular k w a c hw, Finsupp.single_eq_same, Finset.sum_eq_single w,
      ite_eq_left hw]
    · intro v _ hv
      exact ite_eq_right fun e => hv (t.affineRelated_unique k e hw).2
    · simp
  · push Not at h
    simp only [h, ite_false, Finset.sum_const_zero]
    rcases t.affine_reduce k a with ⟨w,b,hb⟩ | ⟨w,hw,hs⟩
    · have e : b ≠ c := by rintro rfl; exact h w hb
      rw [t.foldWeights_regular k w a b hb, Finsupp.single_apply, ite_eq_right e]
    · rw [t.foldWeights_wall k w _ hw hs]
      rfl

/-- A finite decomposition of the product into dominant characters can
be folded termwise, including inputs above the level. -/
theorem verlinde_of_character_product (a b c : Weight t k)
    (s : Finset (Fin t.rank → ℕ)) (m : (Fin t.rank → ℕ) → ℂ)
    (h : t.character k a.val * t.character k b.val = ∑ x ∈ s, m x • t.character k x) :
    t.verlinde k a b c =
      ∑ x ∈ s, m x * t.foldWeights k (Finsupp.single x 1) c := by
  rw [verlinde, t.characterBasis_apply, t.characterBasis_apply, h]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, t.character_repr]

/-- The Kac–Walton formula for a supplied classical tensor-product
decomposition. Only its evaluation on the finite spectrum is needed. -/
theorem kacWalton (a b c : Weight t k)
    (s : Finset (Fin t.rank → ℕ)) (m : (Fin t.rank → ℕ) → ℕ)
    (h : ∀ y, t.character k a.val y * t.character k b.val y =
      ∑ x ∈ s, (m x : ℂ) * t.character k x y) :
    t.verlinde k a b c = ∑ x ∈ s, (m x : ℂ) *
      ∑ w : t.WeylGroup,
        if t.affineRelated k w x c.val then sign (t.rootPairing ℝ) w else 0 := by
  rw [t.verlinde_of_character_product k a b c s (fun i => (m i : ℂ))]
  · simp only [t.foldWeights_entry]
  · funext y
    simpa only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h y

/-- The determinant of a Weyl element as an integer. -/
def weylSign (w : t.WeylGroup) : ℤ :=
  if sign (t.rootPairing ℝ) w = 1 then 1 else -1

@[simp] theorem cast_weylSign (w : t.WeylGroup) :
    (t.weylSign w : ℂ) = sign (t.rootPairing ℝ) w := by
  have hw := sign_sq (t.rootPairing ℝ) w
  rw [← sq, sq_eq_one_iff] at hw
  rcases hw with hp | hn
  · simp [weylSign, hp]
  · norm_num [weylSign, hn]

/-- Integrality follows from a decomposition with classical multiplicities.
The signed sum alone makes no assertion of nonnegativity. -/
theorem kacWalton_integral (a b c : Weight t k)
    (s : Finset (Fin t.rank → ℕ)) (m : (Fin t.rank → ℕ) → ℕ)
    (h : ∀ y, t.character k a.val y * t.character k b.val y =
      ∑ x ∈ s, (m x : ℂ) * t.character k x y) :
    ∃ z : ℤ, t.verlinde k a b c = (z : ℂ) := by
  refine ⟨∑ x ∈ s, (m x : ℤ) *
    ∑ w : t.WeylGroup, if t.affineRelated k w x c.val then t.weylSign w else 0, ?_⟩
  rw [t.kacWalton k a b c s m h]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, apply_ite Int.cast, cast_weylSign,
    Int.cast_zero]

end CatLib.WZW.DynkinType
end
