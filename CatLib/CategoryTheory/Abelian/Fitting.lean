/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:08:28 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # Fitting's lemma for finite-length indecomposables

Among all positive powers of an endomorphism choose one whose image has
minimal length. This image is a direct summand, so on an indecomposable
object the endomorphism is either invertible or nilpotent.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] {X Y : C}

/-- Subobjects of a finite-length object have finite length. -/
theorem HasFiniteLength.of_mono (h : HasFiniteLength X) (i : Y ⟶ X) [Mono i] :
    HasFiniteLength Y := by
  by_cases hi : IsIso i
  · obtain ⟨t, _⟩ := h.some.exists_of_iso (asIso i).symm
    exact ⟨t⟩
  obtain ⟨t, _⟩ := h.some.exists_shorter_of_mono i hi
  exact ⟨t⟩

/-- Only the zero object has an empty list of composition factors. -/
theorem ObjectCompositionSeries.isZero_of_factors_eq_zero (s : ObjectCompositionSeries X)
    (zero : s.factors = 0) : IsZero X := by
  cases s with
  | zero z => exact z
  | snoc => simp [ObjectCompositionSeries.factors] at zero

/-- An epimorphism from a finite-length object to itself is an isomorphism. -/
theorem HasFiniteLength.isIso_of_epi (h : HasFiniteLength X) (p : X ⟶ X) [Epi p] :
    IsIso p := by
  have ex : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  obtain ⟨s⟩ := h.of_mono (kernel.ι p)
  have eq := ObjectCompositionSeries.factors_add ex s h.some h.some
  apply ex.isIso_g_iff.mpr
  exact s.isZero_of_factors_eq_zero (add_right_cancel (eq.symm.trans (zero_add _).symm))

/-- A nonzero retract of an indecomposable object is the whole object.
It suffices that the inclusion followed by the retraction be invertible. -/
theorem isIso_of_retract_of_indecomposable (h : Indecomposable X) (hy : ¬ IsZero Y)
    (i : Y ⟶ X) (r : X ⟶ Y) [IsIso (i ≫ r)] : IsIso i := by
  have m := mono_of_mono i r
  let t : X ⟶ Y := r ≫ inv (i ≫ r)
  have ht : i ≫ t = 𝟙 Y := by simp [t, ← Category.assoc]
  let s := ShortComplex.Splitting.ofExactOfRetraction (ShortComplex.cokernelSequence i)
    (ShortComplex.cokernelSequence_exact i) t ht
    (inferInstanceAs (Epi (cokernel.π i)))
  have z : IsZero (cokernel i) := (h.2 _ _ s.isoBinaryBiproduct).resolve_left hy
  have := Preadditive.epi_of_isZero_cokernel i z
  exact isIso_of_mono_of_epi _

namespace HasFiniteLength

/-- For some positive power the comparison from the image of its square
to its image is an isomorphism. -/
private theorem exists_stable_image (h : HasFiniteLength X) (f : End X) :
    ∃ n : ℕ, n ≠ 0 ∧ IsIso (image.preComp (f ^ n).asHom (f ^ n).asHom) := by
  let P (l : ℕ) := ∃ n : ℕ, n ≠ 0 ∧
    ∃ s : ObjectCompositionSeries (image (f ^ n).asHom), s.length = l
  have ex : ∃ l, P l := by
    obtain ⟨s⟩ := h.of_mono (image.ι (f ^ 1).asHom)
    exact ⟨s.length, 1, one_ne_zero, s, rfl⟩
  obtain ⟨n, hn, s, len⟩ := Nat.find_spec ex
  refine ⟨n, hn, ?_⟩
  by_contra notIso
  obtain ⟨t, lt⟩ := s.exists_shorter_of_mono _ notIso
  apply (Nat.not_le_of_lt (lt.trans_eq len))
  apply Nat.find_min' ex
  refine ⟨n + n, by omega, ?_⟩
  rw [pow_add, End.mul_asHom]
  exact ⟨t, rfl⟩

/-- Fitting's lemma on an indecomposable object of finite length. -/
theorem isUnit_or_isNilpotent (h : HasFiniteLength X) (ind : Indecomposable X) (f : End X) :
    IsUnit f ∨ IsNilpotent f := by
  obtain ⟨n, hn, stable⟩ := h.exists_stable_image f
  let a := (f ^ n).asHom
  let i := image.ι a
  let p := factorThruImage a
  by_cases z : IsZero (image a)
  · right
    refine ⟨n, End.ext ?_⟩
    change a = 0
    exact (image.fac a).symm.trans (by rw [z.eq_zero_of_src (image.ι a), comp_zero])
  have ep : Epi (a ≫ p) := by
    rw [← image.factorThruImage_preComp]
    infer_instance
  have epi : Epi (i ≫ p) := by
    have e : Epi (p ≫ i ≫ p) := by rw [← Category.assoc, image.fac]; exact ep
    exact epi_of_epi p _
  have iso : IsIso (i ≫ p) := (h.of_mono i).isIso_of_epi _
  have mi : IsIso i := isIso_of_retract_of_indecomposable ind z i p
  have mp : IsIso p := IsIso.of_isIso_comp_left i p
  left
  rw [← isUnit_pow_iff hn, isUnit_iff_isIso, ← image.fac (f ^ n).asHom]
  exact inferInstanceAs (IsIso (p ≫ i))

/-- The endomorphism ring of every finite-length indecomposable is local.
No field, linear structure or finiteness of the Hom spaces is needed. -/
theorem isLocalRing_end (h : HasFiniteLength X) (ind : Indecomposable X) :
    IsLocalRing (End X) where
  exists_pair_ne := ⟨1, 0, fun eq => ind.1 ((IsZero.iff_id_eq_zero X).mpr (congrArg End.asHom eq))⟩
  isUnit_or_isUnit_of_add_one := by
    intro a b hab
    rcases h.isUnit_or_isNilpotent ind a with ha | ha
    · exact Or.inl ha
    · right
      rw [show b = 1 - a by rw [← hab, add_sub_cancel_left]]
      exact ha.isUnit_one_sub

end HasFiniteLength
end CatLib
