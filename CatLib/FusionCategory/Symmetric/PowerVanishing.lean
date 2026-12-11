module

public import CatLib.FusionCategory.Symmetric.Positive

/-!
# Vanishing and nonvanishing of Young projectors

For the positive symmetry a projector has zero trace exactly when it vanishes.
Thus `⋀ⁿ X = 0` above the dimension of `X`, whereas `Symⁿ X ≠ 0` for all
`n` if `X ≠ 0`. Compare Etingof et al., *Tensor Categories*, §9.9.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveSymmetric
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
  (h : IsPositiveSymmetric C)
include h

/-- A projective summand with zero symmetric dimension is zero. -/
theorem trace_idempotent_eq_zero_iff {X : C} (f : X ⟶ X) (hf : f ≫ f = f) :
    ribbonTrace ℂ (symmetricRibbon C) X f = 0 ↔ f = 0 := by
  refine ⟨fun ht => ?_, fun e => by rw [e, map_zero]⟩
  obtain ⟨Y, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split X f hf
  have d : symmetricDimension ℂ Y = 0 := by
    rw [← he] at ht
    have cyc := (symmetricRibbon C).trace_cyclic e i
    rw [hi] at cyc
    refine Eq.trans ?_ ht
    apply congrArg (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm
    refine Eq.trans ?_ cyc.symm
    apply End.ext
    rw [RibbonStructure.pivotalDimension_eq_closure, RibbonStructure.trace_eq_closure,
      Category.id_comp]
  have z := of_not_not (fun nz => h.dim_ne_zero Y nz d)
  rw [← he, z.eq_of_tgt e 0, zero_comp]

/-- For `n > dim X` the entire alternating operator vanishes. -/
theorem antisymmetrizer_eq_zero (X : C) {d n : ℕ}
    (hd : symmetricDimension ℂ X = d) (hn : d < n) : antisymmetrizer ℂ X n = 0 := by
  rw [← h.trace_idempotent_eq_zero_iff _ ((tensorCrossing X).neg.projector_idempotent _ _ _),
    trace_antisymmetrizer, hd, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hn, Nat.cast_zero]

/-- A nonzero object has positive integer dimension for this symmetry. -/
theorem exists_dim_pos (X : C) (hx : ¬ IsZero X) :
    ∃ d : ℕ, 0 < d ∧ symmetricDimension ℂ X = d := by
  obtain ⟨z,hz⟩ := integral_of_symmetric X
  have pos := fusionFPDim_pos_of_nonzero ℂ X hx
  rw [hz] at pos
  have hp : 0 < z := by exact_mod_cast pos
  refine ⟨z.toNat, by omega, ?_⟩
  rw [h.dim_eq, hz, Complex.ofReal_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hp.le]

/-- For a nonzero `X`, no symmetric power vanishes. -/
theorem symmetrizer_ne_zero (X : C) (hx : ¬ IsZero X) (n : ℕ) :
    symmetrizer ℂ X n ≠ 0 := by
  obtain ⟨d, hd, e⟩ := h.exists_dim_pos X hx
  intro hz
  have tr := trace_symmetrizer ℂ X n
  rw [hz, map_zero, e, Ring.multichoose_eq, ← Nat.cast_add, ← Nat.cast_one (R := ℂ),
    ← Nat.cast_sub (by omega : 1 ≤ d + n), Ring.choose_natCast] at tr
  exact (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n ≤ d + n - 1)).ne') tr.symm

end CatLib.IsPositiveSymmetric
