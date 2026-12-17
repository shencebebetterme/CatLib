/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:41:50 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.IntegralDimension
public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Exterior powers of objects of nonnegative dimension

EGNO 9.9.13 uses positivity in the ground field. Nonnegative integer dimensions
on simples suffice, since every simple has nonzero pivotal dimension. -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [CharZero k] {C : Type*} [Category* C] [FusionCategory k C]
  [SymmetricCategory C]

/-- In characteristic zero, the exterior power is the image of the alternating idempotent. -/
def exteriorPower (X : C) (n : ℕ) : C := image (antisymmetrizer k X n)

section
variable (h : ∀ X : C, symmetricDimension k X = 0 → IsZero X)
include h

omit [CharZero k] in
/-- Under dimension detection, the trace of an idempotent detects its vanishing. -/
theorem trace_idempotent_eq_zero_iff_of_positive {X : C} (f : X ⟶ X) (hf : f ≫ f = f) :
    ribbonTrace k (symmetricRibbon C) X f = 0 ↔ f = 0 := by
  refine ⟨fun ht => ?_, fun e => by rw [e, map_zero]⟩
  obtain ⟨Y, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split X f hf
  have d : symmetricDimension k Y = 0 := by
    rw [← he] at ht
    have cyc := (symmetricRibbon C).trace_cyclic e i
    rw [hi] at cyc
    refine Eq.trans ?_ ht
    apply congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm
    refine Eq.trans ?_ cyc.symm
    apply End.ext
    rw [RibbonStructure.pivotalDimension_eq_closure, RibbonStructure.trace_eq_closure,
      Category.id_comp]
  have z := h Y d
  rw [← he, z.eq_of_tgt e 0, zero_comp]

/-- For `n > dim X` the entire alternating operator vanishes. -/
theorem antisymmetrizer_eq_zero_of_positive (X : C) {d n : ℕ}
    (hd : symmetricDimension k X = d) (hn : d < n) : antisymmetrizer k X n = 0 := by
  rw [← trace_idempotent_eq_zero_iff_of_positive k h _
      ((tensorCrossing X).neg.projector_idempotent _ _ _),
    trace_antisymmetrizer, hd, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hn, Nat.cast_zero]

end

variable [IsAlgClosed k]

/-- If all simple dimensions are nonnegative integers, dimension detects the zero object. -/
theorem isZero_of_symmetricDimension_eq_zero
    (pos : ∀ i : SimpleClass C, ∃ d : ℕ, symmetricDimension k i.rep = d)
    (X : C) (h : symmetricDimension k X = 0) : IsZero X := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  choose d hd using pos
  have total : ∑ i : SimpleClass C, Module.finrank k (i.rep ⟶ X) * d i = 0 := by
    rw [symmetricDimension, pivotalDimension_sum_simples] at h
    unfold symmetricDimension at hd
    simp only [hd] at h
    exact_mod_cast h
  apply (IsZero.iff_id_eq_zero X).mpr
  refine Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := k) X) ?_
  intro i f
  change f ≫ 𝟙 X = f ≫ 0
  rw [Category.comp_id, comp_zero]
  by_contra hf
  have hi := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨f, hf⟩
  have di : d i ≠ 0 := by
    intro hz
    have eq := hd i
    rw [hz, Nat.cast_zero] at eq
    exact simple_quantumDimension_ne_zero (X := i.rep) k
      ((symmetricRibbon C).toBraidingTwist.toPivotal.iso.app i.rep) eq
  exact (Nat.mul_pos hi (Nat.pos_of_ne_zero di)).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp total i (Finset.mem_univ i))

/-- EGNO 9.9.13. Every exterior power above the dimension vanishes, over any
algebraically closed field of characteristic zero. -/
theorem isZero_exteriorPower_of_lt
    (pos : ∀ i : SimpleClass C, ∃ d : ℕ, symmetricDimension k i.rep = d)
    (X : C) {d n : ℕ} (hd : symmetricDimension k X = d) (hn : d < n) :
    IsZero (exteriorPower k X n) := by
  have hz := antisymmetrizer_eq_zero_of_positive k
    (isZero_of_symmetricDimension_eq_zero k pos) X hd hn
  apply IsZero.of_epi_eq_zero (factorThruImage (antisymmetrizer k X n))
  apply (cancel_mono (image.ι (antisymmetrizer k X n))).mp
  rw [image.fac, hz, zero_comp]

end CatLib
