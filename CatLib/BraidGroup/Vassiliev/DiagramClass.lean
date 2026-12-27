/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Magnus/Canonical, Braid/DiagramClass, Lemmas/Braid/DiagramClass.
-/
module

public import CatLib.BraidGroup.Pure.AssociatedGraded
public import CatLib.BraidGroup.Vassiliev.ChordDiagram
public import CatLib.GroupTheory.GroupAlgebra.Augmentation
public import CatLib.BraidGroup.Pure.Basic
public import CatLib.LieTheory.DrinfeldKohno.Horizontal

@[expose] public section

namespace CatLib.ArtinBraid
open GroupOn Combing CatLib.ChordDiagram CatLib.GroupAlgebra MonoidAlgebra GradedCompletion
variable {k : Type*} [CommRing k]

/-!
## The leading term of a singular pure braid

The desingularization of a singular braid with `d` double points is an element of `I ^ d` times
a braid, and the class of that element in the associated graded ring is the canonical image of
the chord diagram of the singular braid. For a singular braid with trivial permutation it
follows that the term of degree `d` of the Magnus expansion is the chord diagram.
-/

section Singular

open SingularBraidMonoid

variable {n : ℕ}

/-- The desingularization of a singular braid `s` with `d` double points is the product of an
element `y` of `I ^ d` and the braid that results when the double points of `s` are resolved
positively, and the class of `y` in the associated graded ring is the image of the chord diagram
of `s` under the canonical map. -/
theorem exists_desingularize_eq_mul (s : SingularBraidMonoid n) (d : ℕ)
    (hd : s.doublePoints = d) :
    ∃ (y : MonoidAlgebra k ↥((endpointPerm n).ker)) (hy : y ∈ augPow k ↥((endpointPerm n).ker) d),
      desingularize k n s =
          subgroupIncl k ((endpointPerm n).ker) y * single (resolve n 1 s) 1 ∧
        cls k ↥((endpointPerm n).ker) d ⟨y, hy⟩ = canonical k n (chordDiagram k n s) := by
  induction s using induction_on_right generalizing d with
  | one =>
    rw [doublePoints_one] at hd
    subst hd
    refine ⟨1, Submodule.mem_top, ?_, ?_⟩
    · rw [map_one, map_one, map_one, ← one_def, mul_one]
    · rw [chordDiagram_one, map_one]
      exact cls_zero_one
  | braid x b ih =>
    rw [doublePoints_mul, doublePoints_ofBraid, add_zero] at hd
    obtain ⟨y, hy, e1, e2⟩ := ih d hd
    refine ⟨y, hy, ?_, ?_⟩
    · rw [map_mul, map_mul, e1, desingularize_ofBraid, resolve_ofBraid, mul_assoc,
        single_mul_single, mul_one]
    · rw [chordDiagram_mul_ofBraid, e2]
  | tau x i ih =>
    rw [doublePoints_mul, doublePoints_τ] at hd
    subst hd
    obtain ⟨y, hy, e1, e2⟩ := ih _ rfl
    set ρ : GroupOn n := resolve n 1 x with hρ
    set g : ↥((endpointPerm n).ker) :=
      ⟨ρ * Pure.A (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ * ρ⁻¹,
        ((inferInstance : (endpointPerm n).ker.Normal)).conj_mem _ (Pure.A_mem _ _) ρ⟩ with hg
    refine ⟨y * (1 - single g⁻¹ 1), mul_mem_augPow_add hy (one_sub_single_inv_mem g), ?_, ?_⟩
    · rw [map_mul (desingularize k n), map_mul (resolve n 1), e1, desingularize_τ, resolve_τ,
        zpow_one, map_mul, map_sub, map_one, subgroupIncl_single, mul_assoc, mul_assoc]
      congr 1
      rw [mul_sub, sub_mul, one_mul, single_mul_single, single_mul_single, single_mul_single,
        mul_one]
      congr 2
      rw [hg]
      change ρ * (σ i)⁻¹ = (ρ * Pure.A _ _ * ρ⁻¹)⁻¹ * (ρ * σ i)
      rw [Pure.A_adjacent i]
      group
    · have hgen : tau k (SingularBraidMonoid.singularPerm n x ⟨i.val, by omega⟩)
          (SingularBraidMonoid.singularPerm n x ⟨i.val + 1, by omega⟩) = gen k ↥((endpointPerm n).ker) g :=
        (gen_conj_A ρ _ _).symm
      rw [chordDiagram_mul_τ, map_mul, canonical_chord, hgen, ← e2, ← cls_one_sub_single_inv g,
        cls_mul_cls]

/-- **The leading term of a singular pure braid.** If the singular braid `s` has trivial
permutation and `x` is the element of the group algebra of the pure braid group that its
desingularization determines, then the term of the Magnus expansion of `x` whose degree is the
number of double points of `s` is the chord diagram of `s`. -/
theorem leading_eq_chordDiagram {s : SingularBraidMonoid n}
    (hs : SingularBraidMonoid.singularPerm n s = 1) {x : MonoidAlgebra k ↥((endpointPerm n).ker)}
    (hx : MonoidAlgebra.mapDomain Subtype.val x = desingularize k n s) :
    leading k n s.doublePoints x = chordDiagram k n s := by
  obtain ⟨y, hy, e1, e2⟩ := exists_desingularize_eq_mul (k := k) s _ rfl
  have hρ : resolve n 1 s ∈ (endpointPerm n).ker := Pure.mem_iff.2 hs
  have hinj : Function.Injective (subgroupIncl k ((endpointPerm n).ker)) :=
    MonoidAlgebra.mapDomain_injective Subtype.val_injective
  have hxy : x = y * single (⟨resolve n 1 s, hρ⟩ : ↥((endpointPerm n).ker)) 1 := by
    apply hinj
    rw [map_mul, subgroupIncl_single]
    exact hx.trans e1
  have h1 : y * single (⟨resolve n 1 s, hρ⟩ : ↥((endpointPerm n).ker)) (1 : k) =
      y + y * (single (⟨resolve n 1 s, hρ⟩ : ↥((endpointPerm n).ker)) (1 : k) - 1) := by
    rw [mul_sub, mul_one, add_sub_cancel]
  have h2 : y * (single (⟨resolve n 1 s, hρ⟩ : ↥((endpointPerm n).ker)) (1 : k) - 1) ∈
      augPow k ↥((endpointPerm n).ker) (s.doublePoints + 1) :=
    mul_mem_augPow_add hy ((augPow_one k ↥((endpointPerm n).ker)).symm ▸ single_sub_one_mem _)
  rw [hxy, h1, map_add, leading_eq_zero h2, add_zero, ← grLeading_cls n _ ⟨y, hy⟩, e2]
  exact grLeading_canonical (chordDiagram_mem_gradedPart k s)

end Singular

end CatLib.ArtinBraid

/-!
# The canonical map from chord diagrams to the graded pieces of the pure braid group algebra

Let `I` be the augmentation ideal of the group algebra of the pure braid group on `m` strands.
A horizontal chord diagram with `n` chords on `m` strands is the diagram of a singular pure
braid with `n` double points, one for each chord, and the class of that singular braid in
`I ^ n / I ^ (n + 1)` depends only on the diagram. This gives the canonical map from the
diagrams with `n` chords to `I ^ n / I ^ (n + 1)`.

## Main definitions

* `CatLib.ArtinBraid.wordDiagram`, `CatLib.ArtinBraid.wordClass`: the two maps on formal combinations of words of
  chords that the canonical map links.
* `CatLib.ArtinBraid.diagramClass R m n`: the canonical map from the diagrams with `n` chords on `m`
  strands to `I ^ n / I ^ (n + 1)`.
-/

namespace CatLib.ArtinBraid

open CatLib.ChordDiagram MonoidAlgebra CatLib.GroupAlgebra

variable (R : Type*) [CommRing R] (m n : ℕ)

/-- The diagram of a word of `n` chords is a diagram with `n` chords. -/
theorem ofWord_mem_gradedPart_of_length (w : List (Chord m)) (hw : w.length = n) :
    HorizontalAlgebra.ofWord R w ∈ HorizontalAlgebra.gradedPart R m n :=
  Submodule.subset_span ⟨w, hw, rfl⟩

/-- The linear map from the formal combinations of the words of `n` chords on `m` strands onto
the diagrams with `n` chords: a word goes to its diagram. -/
noncomputable def wordDiagram :
    ({w : List (Chord m) // w.length = n} →₀ R) →ₗ[R] ↥(HorizontalAlgebra.gradedPart R m n) :=
  Finsupp.linearCombination R fun w =>
    (⟨HorizontalAlgebra.ofWord R w.1, ofWord_mem_gradedPart_of_length R m n w.1 w.2⟩ :
      ↥(HorizontalAlgebra.gradedPart R m n))

/-- The product of the elements `A s t - 1` attached to the chords of a word of `n` chords
lies in the `n`-th power of the augmentation ideal. -/
theorem wordResolution_mem_pow (w : List (Chord m)) (hw : w.length = n) :
    wordResolution R w ∈ (augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R := by
  rw [augmentationIdeal_pow_restrictScalars, ← hw]
  exact wordResolution_mem w

/-- The product of the elements `A s t - 1` attached to the chords of a word of `n` chords
lies in the `n`-th power of the augmentation ideal, written as a submodule. -/
theorem wordResolution_mem_augPow (w : List (Chord m)) (hw : w.length = n) :
    wordResolution R w ∈ augPow R ↥((endpointPerm m).ker) n := by
  rw [← hw]
  exact wordResolution_mem w

/-- The linear map from the formal combinations of the words of `n` chords on `m` strands to
`I ^ n / I ^ (n + 1)`: a word goes to the class of the product of the elements `A s t - 1`
attached to its chords `{s, t}`, in the order of the word. -/
noncomputable def wordClass :
    ({w : List (Chord m) // w.length = n} →₀ R) →ₗ[R]
      ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R) ⧸
        ((augmentationIdeal R ↥((endpointPerm m).ker) ^ (n + 1)).restrictScalars R).submoduleOf
          ((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R) :=
  Submodule.mkQ _ ∘ₗ Finsupp.linearCombination R fun w =>
    (⟨wordResolution R w.1, wordResolution_mem_pow R m n w.1 w.2⟩ :
      ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R))

/-- Every combination of diagrams with `n` chords is the image of a formal combination of
words of `n` chords. -/
theorem wordDiagram_surjective : Function.Surjective (wordDiagram R m n) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.map_injective_of_injective
    (HorizontalAlgebra.gradedPart R m n).injective_subtype
  have h : (HorizontalAlgebra.gradedPart R m n).subtype ∘ₗ wordDiagram R m n =
      Finsupp.linearCombination R fun w : {w : List (Chord m) // w.length = n} =>
        HorizontalAlgebra.ofWord R w.1 := by
    refine Finsupp.lhom_ext fun w a => ?_
    simp [wordDiagram]
  rw [Submodule.map_subtype_top, ← LinearMap.range_comp, h, Finsupp.range_linearCombination,
    HorizontalAlgebra.gradedPart]
  congr 1
  ext D
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.1, w.2, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

/-- The image under the canonical algebra map to the associated graded ring of the diagram of a
formal combination of words is the class of the corresponding combination of products of the
elements `A s t - 1`. -/
theorem canonical_wordDiagram (f : {w : List (Chord m) // w.length = n} →₀ R) :
    canonical R m (wordDiagram R m n f : HorizontalAlgebra R m) =
      cls R ↥((endpointPerm m).ker) n
        (Finsupp.linearCombination R (fun w : {w : List (Chord m) // w.length = n} =>
          (⟨wordResolution R w.1, wordResolution_mem_augPow R m n w.1 w.2⟩ :
            ↥(augPow R ↥((endpointPerm m).ker) n))) f) := by
  have h : (canonical R m).toLinearMap ∘ₗ (HorizontalAlgebra.gradedPart R m n).subtype ∘ₗ
        wordDiagram R m n =
      cls R ↥((endpointPerm m).ker) n ∘ₗ
        Finsupp.linearCombination R (fun w : {w : List (Chord m) // w.length = n} =>
          (⟨wordResolution R w.1, wordResolution_mem_augPow R m n w.1 w.2⟩ :
            ↥(augPow R ↥((endpointPerm m).ker) n))) := by
    refine Finsupp.lhom_ext fun w a => ?_
    obtain ⟨w, rfl⟩ := w
    simp only [LinearMap.comp_apply, wordDiagram, Finsupp.linearCombination_single, map_smul,
      Submodule.subtype_apply, AlgHom.toLinearMap_apply]
    rw [canonical_ofWord]
  exact LinearMap.congr_fun h f

/-- The element of the group algebra that a formal combination of words determines in the
`n`-th power of the augmentation ideal does not depend on the form in which that power is
written. -/
theorem coe_linearCombination_wordResolution
    (f : {w : List (Chord m) // w.length = n} →₀ R) :
    ((Finsupp.linearCombination R (fun w : {w : List (Chord m) // w.length = n} =>
        (⟨wordResolution R w.1, wordResolution_mem_pow R m n w.1 w.2⟩ :
          ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R))) f :
        ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R)) :
        MonoidAlgebra R ↥((endpointPerm m).ker)) =
      ((Finsupp.linearCombination R (fun w : {w : List (Chord m) // w.length = n} =>
        (⟨wordResolution R w.1, wordResolution_mem_augPow R m n w.1 w.2⟩ :
          ↥(augPow R ↥((endpointPerm m).ker) n))) f : ↥(augPow R ↥((endpointPerm m).ker) n)) :
        MonoidAlgebra R ↥((endpointPerm m).ker)) := by
  rw [← Submodule.subtype_apply, ← Submodule.subtype_apply,
    LinearMap.map_finsupp_linearCombination, LinearMap.map_finsupp_linearCombination]
  rfl

/-- A formal combination of words of `n` chords whose diagram vanishes has a class that
vanishes: the corresponding combination of products of the elements `A s t - 1` lies in
`I ^ (n + 1)`. -/
theorem ker_wordDiagram_le :
    LinearMap.ker (wordDiagram R m n) ≤ LinearMap.ker (wordClass R m n) := by
  intro f hf
  have h1 := canonical_wordDiagram R m n f
  rw [LinearMap.mem_ker.1 hf, ZeroMemClass.coe_zero, map_zero] at h1
  have h2 := (cls_eq_zero_iff _).1 h1.symm
  rw [LinearMap.mem_ker, wordClass, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  change (_ : MonoidAlgebra R ↥((endpointPerm m).ker)) ∈
    (augmentationIdeal R ↥((endpointPerm m).ker) ^ (n + 1)).restrictScalars R
  rw [augmentationIdeal_pow_restrictScalars, Submodule.subtype_apply,
    coe_linearCombination_wordResolution]
  exact h2

/-- The canonical map from the horizontal chord diagrams with `n` chords on `m` strands to the
quotient `I ^ n / I ^ (n + 1)` of the powers of the augmentation ideal `I` of the group algebra
of the pure braid group on `m` strands. It is the linear map that sends the diagram whose
chords, from the top, are `{s₁, t₁}`, …, `{sₙ, tₙ}` to the class of the product
`(A s₁ t₁ - 1) * ⋯ * (A sₙ tₙ - 1)`; it sends the chord diagram of a singular pure braid with
`n` double points to the class of that singular braid.

See more: cdm-vassiliev-book p.363
Convention: coefficients lie in any commutative ring `R` (the source takes the integers); as for paths in its Section 12.2, the chord joining the strands `s` and `t` corresponds to the class of `A s t - 1`, and a product of diagrams, the first factor on top, to the product of the classes in the same order. -/
noncomputable def diagramClass :
    ↥(HorizontalAlgebra.gradedPart R m n) →ₗ[R]
      ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R) ⧸
        ((augmentationIdeal R ↥((endpointPerm m).ker) ^ (n + 1)).restrictScalars R).submoduleOf
          ((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R) :=
  (LinearMap.ker (wordDiagram R m n)).liftQ (wordClass R m n) (ker_wordDiagram_le R m n) ∘ₗ
    ((wordDiagram R m n).quotKerEquivOfSurjective
      (wordDiagram_surjective R m n)).symm.toLinearMap

end CatLib.ArtinBraid

/-!
# The canonical map from chord diagrams to the graded pieces: lemmas

The canonical map `CatLib.ArtinBraid.diagramClass` is the degree-`n` part of the canonical algebra map
`CatLib.ArtinBraid.canonical` to the associated graded ring (`CatLib.ArtinBraid.diagramClass_eq_mk_iff`). Hence it
sends the diagram of a word to the class of the resolution of the word, the chord diagram of
a singular pure braid to the class of that braid, and the term of degree `n` of the Magnus
expansion is a left inverse of it.
-/

namespace CatLib.ArtinBraid

open CatLib.ChordDiagram MonoidAlgebra CatLib.GroupAlgebra SingularBraidMonoid

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- The canonical map sends the diagram of a formal combination of words to its class. -/
theorem diagramClass_wordDiagram (f : {w : List (Chord m) // w.length = n} →₀ R) :
    diagramClass R m n (wordDiagram R m n f) = wordClass R m n f := by
  rw [diagramClass, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have h : ((wordDiagram R m n).quotKerEquivOfSurjective (wordDiagram_surjective R m n)).symm
      (wordDiagram R m n f) = Submodule.Quotient.mk f := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [h, Submodule.liftQ_apply]

/-- An element of the `n`-th power of the augmentation ideal, in either of its two forms. -/
theorem mem_augPow_of_mem_pow
    (x : ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R)) :
    (x : MonoidAlgebra R ↥((endpointPerm m).ker)) ∈ augPow R ↥((endpointPerm m).ker) n := by
  rw [← augmentationIdeal_pow_restrictScalars]
  exact x.2

/-- The canonical map sends a combination `D` of diagrams with `n` chords to the class of `x`
if and only if the canonical algebra map to the associated graded ring sends `D` to the class
of `x` in degree `n`. -/
theorem diagramClass_eq_mk_iff (D : ↥(HorizontalAlgebra.gradedPart R m n))
    (x : ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R)) :
    diagramClass R m n D = Submodule.Quotient.mk x ↔
      canonical R m (D : HorizontalAlgebra R m) =
        cls R ↥((endpointPerm m).ker) n ⟨x, mem_augPow_of_mem_pow x⟩ := by
  obtain ⟨f, rfl⟩ := wordDiagram_surjective R m n D
  rw [diagramClass_wordDiagram, canonical_wordDiagram, cls_eq_cls_iff, wordClass,
    LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change (_ - x : ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R)).1 ∈
    (augmentationIdeal R ↥((endpointPerm m).ker) ^ (n + 1)).restrictScalars R ↔ _
  rw [augmentationIdeal_pow_restrictScalars, Submodule.coe_sub,
    coe_linearCombination_wordResolution]

/-- The canonical map sends the diagram of a word of `n` chords to the class of the product of
the elements `A s t - 1` attached to its chords. -/
theorem diagramClass_ofWord (w : List (Chord m)) (hw : w.length = n) :
    diagramClass R m n ⟨HorizontalAlgebra.ofWord R w, Submodule.subset_span ⟨w, hw, rfl⟩⟩ =
      Submodule.Quotient.mk ⟨wordResolution R w, wordResolution_mem_pow R m n w hw⟩ := by
  rw [diagramClass_eq_mk_iff]
  subst hw
  exact canonical_ofWord w

/-- The canonical map sends the chord diagram of a singular braid with trivial permutation and
`n` double points to the class of the element of the group algebra of the pure braid group
that the desingularization of the singular braid determines. -/
theorem diagramClass_chordDiagram {s : SingularBraidMonoid m}
    (hs : SingularBraidMonoid.singularPerm m s = 1) (hd : s.doublePoints = n)
    (D : ↥(HorizontalAlgebra.gradedPart R m n))
    (x : ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R))
    (hD : (D : HorizontalAlgebra R m) = chordDiagram R m s)
    (hx : MonoidAlgebra.mapDomain Subtype.val x.val = desingularize R m s) :
    diagramClass R m n D = Submodule.Quotient.mk x := by
  rw [diagramClass_eq_mk_iff, hD]
  obtain ⟨y, hy, e1, e2⟩ := exists_desingularize_eq_mul (k := R) s n hd
  rw [← e2, cls_eq_cls_iff]
  have hρ : resolve m 1 s ∈ (endpointPerm m).ker := Pure.mem_iff.2 hs
  have hinj : Function.Injective (subgroupIncl R ((endpointPerm m).ker)) :=
    MonoidAlgebra.mapDomain_injective Subtype.val_injective
  have hxy : x.val = y * single (⟨resolve m 1 s, hρ⟩ : ↥((endpointPerm m).ker)) 1 := by
    apply hinj
    rw [map_mul, subgroupIncl_single]
    exact hx.trans e1
  change y - x.val ∈ augPow R ↥((endpointPerm m).ker) (n + 1)
  have h1 : y - x.val =
      -(y * (single (⟨resolve m 1 s, hρ⟩ : ↥((endpointPerm m).ker)) (1 : R) - 1)) := by
    rw [hxy, mul_sub, mul_one, neg_sub]
  rw [h1]
  exact neg_mem (mul_mem_augPow_add hy
    ((augPow_one R ↥((endpointPerm m).ker)).symm ▸ single_sub_one_mem _))

/-- The term of degree `n` of the Magnus expansion is a left inverse of the canonical map: if
the canonical map sends `D` to the class of `x`, then the term of degree `n` of the Magnus
expansion of `x` is `D`. -/
theorem leading_eq_of_diagramClass_eq {D : ↥(HorizontalAlgebra.gradedPart R m n)}
    {x : ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R)}
    (h : diagramClass R m n D = Submodule.Quotient.mk x) :
    leading R m n (x : MonoidAlgebra R ↥((endpointPerm m).ker)) = D := by
  rw [diagramClass_eq_mk_iff] at h
  have h1 := grLeading_canonical (k := R) D.2
  rwa [h, grLeading_cls] at h1

/-- A product of three chords is a diagram with three chords. -/
theorem chord_mul_chord_mul_chord_mem (a b c d e f : Fin m) (hab : a ≠ b) (hcd : c ≠ d)
    (hef : e ≠ f) :
    HorizontalAlgebra.chord R a b hab * HorizontalAlgebra.chord R c d hcd *
        HorizontalAlgebra.chord R e f hef ∈ HorizontalAlgebra.gradedPart R m 3 :=
  SetLike.mul_mem_graded (i := 1 + 1) (j := 1)
    (SetLike.mul_mem_graded (i := 1) (j := 1) (HorizontalAlgebra.chord_mem_gradedPart_one a b hab)
      (HorizontalAlgebra.chord_mem_gradedPart_one c d hcd))
    (HorizontalAlgebra.chord_mem_gradedPart_one e f hef)

/-- The element `1` of the group algebra lies in the zeroth power of the augmentation ideal. -/
theorem one_mem_pow_zero :
    (1 : MonoidAlgebra R ↥((endpointPerm m).ker)) ∈
      (augmentationIdeal R ↥((endpointPerm m).ker) ^ 0).restrictScalars R := by
  rw [augmentationIdeal_pow_restrictScalars]
  exact Submodule.mem_top

/-- For an element `g` of the pure braid group, `g - 1` lies in the first power of the
augmentation ideal. -/
theorem single_sub_one_mem_pow_one (g : ↥((endpointPerm m).ker)) :
    single g (1 : R) - 1 ∈ (augmentationIdeal R ↥((endpointPerm m).ker) ^ 1).restrictScalars R := by
  rw [augmentationIdeal_pow_restrictScalars, augPow_one]
  exact single_sub_one_mem g

/-- The product of an element of the `a`-th power and an element of the `b`-th power of the
augmentation ideal lies in the `(a + b)`-th power. -/
theorem mul_mem_pow_add {a b : ℕ}
    (x : ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ a).restrictScalars R))
    (y : ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ b).restrictScalars R)) :
    (x : MonoidAlgebra R ↥((endpointPerm m).ker)) * y ∈
      (augmentationIdeal R ↥((endpointPerm m).ker) ^ (a + b)).restrictScalars R := by
  rw [augmentationIdeal_pow_restrictScalars]
  exact mul_mem_augPow_add (mem_augPow_of_mem_pow x) (mem_augPow_of_mem_pow y)

/-- The canonical map is multiplicative: if it sends `D₁` to the class of `x₁` and `D₂` to the
class of `x₂`, then it sends the product `D₁ * D₂`, in which `D₁` is on top, to the class of
`x₁ * x₂`. -/
theorem diagramClass_mul {a b : ℕ} (D₁ : ↥(HorizontalAlgebra.gradedPart R m a))
    (D₂ : ↥(HorizontalAlgebra.gradedPart R m b))
    (x₁ : ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ a).restrictScalars R))
    (x₂ : ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ b).restrictScalars R))
    (h₁ : diagramClass R m a D₁ = Submodule.Quotient.mk x₁)
    (h₂ : diagramClass R m b D₂ = Submodule.Quotient.mk x₂) :
    diagramClass R m (a + b)
        ⟨(D₁ : HorizontalAlgebra R m) * D₂, SetLike.mul_mem_graded D₁.2 D₂.2⟩ =
      Submodule.Quotient.mk ⟨(x₁ : MonoidAlgebra R ↥((endpointPerm m).ker)) * x₂,
        mul_mem_pow_add x₁ x₂⟩ := by
  rw [diagramClass_eq_mk_iff] at h₁ h₂ ⊢
  rw [map_mul, h₁, h₂, cls_mul_cls]

/-- A product of two chords is a diagram with two chords. -/
theorem chord_mul_chord_mem (a b c d : Fin m) (hab : a ≠ b) (hcd : c ≠ d) :
    HorizontalAlgebra.chord R a b hab * HorizontalAlgebra.chord R c d hcd ∈
      HorizontalAlgebra.gradedPart R m 2 :=
  SetLike.mul_mem_graded (i := 1) (j := 1) (HorizontalAlgebra.chord_mem_gradedPart_one a b hab)
    (HorizontalAlgebra.chord_mem_gradedPart_one c d hcd)

/-- For elements `g`, `h` of the pure braid group, `(g - 1) * (h - 1)` lies in the square of
the augmentation ideal. -/
theorem single_sub_one_mul_mem_pow_two (g h : ↥((endpointPerm m).ker)) :
    (single g (1 : R) - 1) * (single h (1 : R) - 1) ∈
      (augmentationIdeal R ↥((endpointPerm m).ker) ^ 2).restrictScalars R := by
  rw [augmentationIdeal_pow_restrictScalars]
  exact mul_mem_augPow_succ (single_sub_one_mem g)
    ((augPow_one R ↥((endpointPerm m).ker)).symm ▸ single_sub_one_mem h)

/-- The canonical map sends the diagram with the chord joining `i` and `j` on top of the chord
joining `k` and `l` to the class of `(A i j - 1) * (A k l - 1)`. -/
theorem diagramClass_chord_mul_chord (i j k l : Fin m) (hij : i ≠ j) (hkl : k ≠ l) :
    diagramClass R m 2
        ⟨HorizontalAlgebra.chord R i j hij * HorizontalAlgebra.chord R k l hkl,
          chord_mul_chord_mem i j k l hij hkl⟩ =
      Submodule.Quotient.mk
        ⟨(single (⟨Pure.A i j, Pure.A_mem i j⟩ : ↥((endpointPerm m).ker))
            (1 : R) - 1) *
          (single (⟨Pure.A k l, Pure.A_mem k l⟩ : ↥((endpointPerm m).ker))
            (1 : R) - 1), single_sub_one_mul_mem_pow_two _ _⟩ := by
  rw [diagramClass_eq_mk_iff, map_mul, canonical_chord, canonical_chord, tau, tau, gen_mul_gen]

/-- The canonical map is injective. -/
theorem diagramClass_injective : Function.Injective (diagramClass R m n) := by
  intro D D' h
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (diagramClass R m n D)
  have h1 := leading_eq_of_diagramClass_eq hx.symm
  have h2 := leading_eq_of_diagramClass_eq (h ▸ hx.symm)
  exact Subtype.ext (h1.symm.trans h2)

/-- The canonical map is surjective. -/
theorem diagramClass_surjective : Function.Surjective (diagramClass R m n) := by
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have h : cls R ↥((endpointPerm m).ker) n ⟨x, mem_augPow_of_mem_pow x⟩ ∈
      Submodule.map (canonical R m).toLinearMap (HorizontalAlgebra.gradedPart R m n) := by
    rw [map_canonical_gradedPart]
    exact ⟨_, rfl⟩
  obtain ⟨D, hD, e⟩ := h
  exact ⟨⟨D, hD⟩, (diagramClass_eq_mk_iff _ _).2 e⟩

/-!
### Every diagram is the chord diagram of a singular pure braid

For every word of chords there is a singular braid with trivial permutation that has one double
point for each chord of the word and whose chord diagram is the diagram of the word. Hence the
canonical map is the only linear map that sends the chord diagram of each singular pure braid
with `n` double points to the class of that braid.
-/

section Words

open GroupOn

/-- Two distinct strands are the images of the first two strands under the permutation of some
braid. -/
theorem exists_endpointPerm_eq_two {i j : Fin m} (hij : i ≠ j) (h : 1 < m) :
    ∃ β : GroupOn m, endpointPerm m β ⟨0, by omega⟩ = i ∧
      endpointPerm m β ⟨1, h⟩ = j := by
  have hf : Function.Injective ![(⟨0, by omega⟩ : Fin m), ⟨1, h⟩] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]
  have hg : Function.Injective ![i, j] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij, hij.symm]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ _ hf hg
  obtain ⟨β, rfl⟩ := endpointPerm_surjective m π
  exact ⟨β, hπ 0, hπ 1⟩

variable (R) in
/-- For every chord there is a singular braid with trivial permutation and one double point
whose chord diagram is that chord: a braid that brings the two strands of the chord to the
first two positions, a double point between them followed by a crossing, and the inverse
braid. -/
theorem exists_singular_chordDiagram_eq_ι (c : Chord m) :
    ∃ s : SingularBraidMonoid m, SingularBraidMonoid.singularPerm m s = 1 ∧ s.doublePoints = 1 ∧
      chordDiagram R m s = HorizontalAlgebra.ι R c := by
  obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
  have h1 : 1 < m := by
    by_contra hn
    have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 (by omega)
    exact hij (Subsingleton.elim i j)
  obtain ⟨β, hi, hj⟩ := exists_endpointPerm_eq_two hij h1
  have h0 : 0 < m - 1 := by omega
  refine ⟨ofBraid m β * τ ⟨0, h0⟩ * ofBraid m (σ ⟨0, h0⟩ * β⁻¹), ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, singularPerm_ofBraid, singularPerm_τ, singularPerm_ofBraid, ← map_mul, ← map_mul]
    have e : β * σ ⟨0, h0⟩ * (σ ⟨0, h0⟩ * β⁻¹) = β * σ (⟨0, h0⟩ : Fin (m - 1)) ^ 2 * β⁻¹ := by
      rw [pow_two]
      simp only [mul_assoc]
    rw [e, map_mul, map_mul, Pure.mem_iff.mp (Pure.σ_sq_mem _), mul_one, ← map_mul, mul_inv_cancel, map_one]
  · rw [doublePoints_mul, doublePoints_mul, doublePoints_ofBraid, doublePoints_τ,
      doublePoints_ofBraid]
  · rw [chordDiagram_mul_ofBraid, chordDiagram_mul_τ, chordDiagram_ofBraid, one_mul]
    simp only [singularPerm_ofBraid, hi, hj]
    rfl

variable (R) in
/-- For every word of chords there is a singular braid with trivial permutation that has one
double point for each chord of the word and whose chord diagram is the diagram of the word. -/
theorem exists_singular_chordDiagram_eq_ofWord (w : List (Chord m)) :
    ∃ s : SingularBraidMonoid m, SingularBraidMonoid.singularPerm m s = 1 ∧
      s.doublePoints = w.length ∧ chordDiagram R m s = HorizontalAlgebra.ofWord R w := by
  induction w with
  | nil =>
    exact ⟨1, map_one _, doublePoints_one, by
      rw [chordDiagram_one, HorizontalAlgebra.ofWord_nil]⟩
  | cons c w ih =>
    obtain ⟨s, hs, hd, hD⟩ := ih
    obtain ⟨t, ht, htd, htD⟩ := exists_singular_chordDiagram_eq_ι R c
    refine ⟨t * s, by rw [map_mul, ht, hs, one_mul], ?_, ?_⟩
    · rw [doublePoints_mul, htd, hd, List.length_cons, Nat.add_comm]
    · rw [chordDiagram_mul_of_singularPerm_eq_one R ht, htD, hD, HorizontalAlgebra.ofWord_cons]

/-- The canonical map is the only linear map that sends the chord diagram of each singular braid
with trivial permutation and `n` double points to the class of that singular braid. -/
theorem eq_diagramClass_of_forall_chordDiagram
    (c : ↥(HorizontalAlgebra.gradedPart R m n) →ₗ[R]
      ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R) ⧸
        ((augmentationIdeal R ↥((endpointPerm m).ker) ^ (n + 1)).restrictScalars R).submoduleOf
          ((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R))
    (hc : ∀ s : SingularBraidMonoid m, SingularBraidMonoid.singularPerm m s = 1 →
      s.doublePoints = n → ∀ (D : ↥(HorizontalAlgebra.gradedPart R m n))
        (x : ↥((augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R)),
        (D : HorizontalAlgebra R m) = chordDiagram R m s →
        MonoidAlgebra.mapDomain Subtype.val x.val = desingularize R m s →
        c D = Submodule.Quotient.mk x) :
    c = diagramClass R m n := by
  refine LinearMap.ext fun D => ?_
  obtain ⟨f, rfl⟩ := wordDiagram_surjective R m n D
  have h : c ∘ₗ wordDiagram R m n = diagramClass R m n ∘ₗ wordDiagram R m n := by
    refine Finsupp.lhom_ext fun w a => ?_
    obtain ⟨s, hs, hd, hD⟩ := exists_singular_chordDiagram_eq_ofWord R w.1
    obtain ⟨y, hy, hys⟩ := exists_subgroupIncl_eq_desingularize R hs
    have hy' : y ∈ (augmentationIdeal R ↥((endpointPerm m).ker) ^ n).restrictScalars R := by
      rw [augmentationIdeal_pow_restrictScalars, ← w.2, ← hd]
      exact hy
    have hw : wordDiagram R m n (Finsupp.single w a) =
        a • (⟨HorizontalAlgebra.ofWord R w.1, ofWord_mem_gradedPart_of_length R m n w.1 w.2⟩ :
          ↥(HorizontalAlgebra.gradedPart R m n)) := by
      rw [wordDiagram, Finsupp.linearCombination_single]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hw, map_smul, map_smul,
      hc s hs (hd.trans w.2) _ ⟨y, hy'⟩ hD.symm hys.symm,
      diagramClass_chordDiagram hs (hd.trans w.2) _ ⟨y, hy'⟩ hD.symm hys.symm]
  exact LinearMap.congr_fun h f

end Words

end CatLib.ArtinBraid
