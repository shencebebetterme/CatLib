/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/VassilievExamples, Braid/UniversalVassiliev, Braid/Magnus/Universal, Lemmas/Braid/UniversalVassiliev.
-/
module

public import CatLib.GroupTheory.GroupAlgebra.BaseChange
public import CatLib.BraidGroup.Pure.Basic
public import CatLib.BraidGroup.Vassiliev.ChordDiagram
public import CatLib.RingTheory.GradedCompletion
public import CatLib.BraidGroup.Vassiliev.DiagramClass
public import CatLib.BraidGroup.Pure.AssociatedGraded
public import CatLib.GroupTheory.GroupAlgebra.Augmentation

@[expose] public section

namespace CatLib.ArtinBraid.SingularBraidMonoid
variable {n : ℕ} (R : Type*) [CommRing R]

/-- Desingularization commutes with extension of scalars from the integers. -/
theorem mapRingHom_desingularize (x : SingularBraidMonoid n) :
    MonoidAlgebra.mapRingHom (GroupOn n) (Int.castRingHom R) (desingularize ℤ n x) =
      desingularize R n x := by
  induction x using SingularBraidMonoid.induction_on with
  | one => simp
  | braid b x ih => simp [ih]
  | tau i x ih => simp [desingularize_τ, ih]

end CatLib.ArtinBraid.SingularBraidMonoid

/-!
# Universal Vassiliev invariants of pure braids

A map from the pure braid group on `m` strands to the completed algebra of horizontal chord
diagrams on `m` strands is a universal Vassiliev invariant when its linear extension takes every
singular pure braid with `n` double points to the chord diagram of that singular braid plus
terms of degree greater than `n`.

## Main definitions

* `CatLib.ArtinBraid.IsUniversalVassiliev Z`: the map `Z` on pure braids is a universal Vassiliev invariant.
-/

namespace CatLib.ArtinBraid

open CatLib.ChordDiagram

/-- A map `Z` from the pure braid group on `m` strands to the graded completion of the algebra
of horizontal chord diagrams on `m` strands is a universal Vassiliev invariant of pure braids
when its linear extension takes every singular pure braid with `n` double points to the chord
diagram of that singular braid plus terms of degree greater than `n`. A singular braid `s` with
trivial permutation is read in the group algebra of the pure braid group as the element `x`
that its desingularization determines; the condition on `s` is that the value of the linear
extension of `Z` at `x` has no term of degree less than the number of double points of `s`, and
that its term of that degree is the chord diagram of `s`.

See more: standard textbooks
Convention: coefficients lie in any commutative ring `k` (the sources take the rationals); the singular braids are those with trivial permutation, each read as the element of the group algebra of pure braids whose image in the group algebra of all braids is its desingularization. -/
def IsUniversalVassiliev {k : Type*} [CommRing k] {m : ℕ}
    (Z : ↥((endpointPerm m).ker) → GradedCompletion (HorizontalAlgebra.gradedPart k m)) : Prop :=
  ∀ s : SingularBraidMonoid m, SingularBraidMonoid.singularPerm m s = 1 →
    ∃ x : MonoidAlgebra k ↥((endpointPerm m).ker),
      MonoidAlgebra.mapDomain Subtype.val x = SingularBraidMonoid.desingularize k m s ∧
      (∀ d < s.doublePoints,
        GradedCompletion.component (HorizontalAlgebra.gradedPart k m) d
          (Finsupp.linearCombination k Z x.coeff) = 0) ∧
      GradedCompletion.component (HorizontalAlgebra.gradedPart k m) s.doublePoints
          (Finsupp.linearCombination k Z x.coeff) =
        SingularBraidMonoid.chordDiagram k m s

end CatLib.ArtinBraid

/-!
# The Magnus expansion of pure braids as a universal Vassiliev invariant

The Magnus expansion of pure braids on `m` strands is injective on the graded pieces of the
filtration of the group algebra by the powers of the augmentation ideal
(`CatLib.ArtinBraid.mem_augPow_succ_of_leading_eq_zero`).  Consequences:

* an element whose expansion has no terms of degree less than `n` lies in the `n`-th power of
  the augmentation ideal (`CatLib.ArtinBraid.mem_augPow_of_magnusLin_mem_degreeGE`);
* in characteristic zero the Magnus expansion is injective on pure braids
  (`CatLib.ArtinBraid.magnus_injective`);
* in characteristic zero two distinct pure braids are told apart by a Vassiliev invariant with
  values in the ring of coefficients (`CatLib.ArtinBraid.exists_isVassilievOn_intCast_ne`);
* taking the term of degree `n` induces a linear isomorphism from the `n`-th graded piece of the
  group algebra onto the span of the diagrams with `n` chords, whose inverse is the canonical
  map `CatLib.ArtinBraid.diagramClass` (`CatLib.ArtinBraid.exists_gradedEquiv_magnus`).
-/

open MonoidAlgebra CatLib.GroupAlgebra CatLib.ChordDiagram GradedCompletion

namespace CatLib.ArtinBraid

open SingularBraidMonoid

section CommRing

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The linear extension over `R` of a function on braids, on the desingularization of a
singular braid, is the extension of the function by the Vassiliev skein relation. -/
lemma lin_desingularize {V : Type*} [AddCommGroup V] [Module R V] (v : GroupOn m → V)
    (s : SingularBraidMonoid m) : lin R v (desingularize R m s) = skeinExtension v s := by
  rw [← mapRingHom_desingularize, lin_mapRingHom_intCast, skeinExtension_eq_linExt]

/-- The linear extension of a Vassiliev invariant of pure braids of order at most `n` kills the
`(n + 1)`-st power of the augmentation ideal of the group algebra over `R`. -/
theorem lin_eq_zero_of_isVassilievOn {V : Type*} [AddCommGroup V] [Module R V] {n : ℕ}
    {v : GroupOn m → V} (hv : IsVassilievOn (1 : Equiv.Perm (Fin m)) n v)
    {x : MonoidAlgebra R ↥((endpointPerm m).ker)} (hx : x ∈ augPow R ↥((endpointPerm m).ker) (n + 1)) :
    lin R (fun p : ↥((endpointPerm m).ker) => v p) x = 0 := by
  rw [← span_singular_eq_augPow] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨s, hs, hd, hy⟩
    rw [lin_comp_mapDomain R Subtype.val v, hy, lin_desingularize]
    exact hv s hs (by omega)
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro c a _ ha
    rw [map_smul, ha, smul_zero]

variable {R m}

/-- An element of the group algebra of the pure braid group whose Magnus expansion has no terms
of degree less than `n` lies in the `n`-th power of the augmentation ideal. -/
theorem mem_augPow_of_magnusLin_mem_degreeGE {n : ℕ} {x : MonoidAlgebra R ↥((endpointPerm m).ker)}
    (hx : magnusLin R m x ∈ degreeGE (HorizontalAlgebra.gradedPart R m) n) :
    x ∈ augPow R ↥((endpointPerm m).ker) n := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih =>
    exact mem_augPow_succ_of_leading_eq_zero (ih (degreeGE_antitone _ (Nat.le_succ n) hx))
      (mem_degreeGE.1 hx n (Nat.lt_succ_self n))

variable (R m)

/-- The Magnus expansion is injective on pure braids, over a ring of coefficients of
characteristic zero. -/
theorem magnus_injective [CharZero R] : Function.Injective (magnus R m) := by
  intro β γ h
  by_contra hne
  have hg : γ⁻¹ * β ≠ 1 := fun h1 => hne (inv_mul_eq_one.1 h1).symm
  obtain ⟨k, v, hv, hvne⟩ := dimSeparated_pureBraidGroup m (γ⁻¹ * β) hg
  have h1 : single β (1 : R) - single γ 1 ∈ augPow R ↥((endpointPerm m).ker) k := by
    refine mem_augPow_of_magnusLin_mem_degreeGE ?_
    rw [map_sub, magnusLin_single, magnusLin_single, one_smul, one_smul, h, sub_self]
    exact zero_mem _
  have h2 : single (γ⁻¹ * β) (1 : R) - 1 ∈ augPow R ↥((endpointPerm m).ker) k := by
    have h3 := mul_mem_augPow_left (single γ⁻¹ (1 : R)) h1
    rwa [mul_sub, single_mul_single, single_mul_single, inv_mul_cancel, mul_one, ← one_def]
      at h3
  have h4 := lin_intCast_eq_zero R hv h2
  rw [map_sub, lin_single, one_def, lin_single, one_smul, one_smul, sub_eq_zero] at h4
  exact hvne (Int.cast_injective h4)

/-- Over a ring of coefficients of characteristic zero, two distinct pure braids take different
values under a Vassiliev invariant of pure braids with values in the ring: an integer-valued
one, read in the ring. -/
theorem exists_isVassilievOn_intCast_ne [CharZero R] {β γ : ↥((endpointPerm m).ker)} (h : β ≠ γ) :
    ∃ (n : ℕ) (v : GroupOn m → R),
      IsVassilievOn (1 : Equiv.Perm (Fin m)) n v ∧ v β ≠ v γ := by
  have hne : (β : GroupOn m) ≠ γ := fun h' => h (Subtype.ext h')
  have hperm : endpointPerm m β = endpointPerm m γ := by
    rw [Pure.mem_iff.1 β.2, Pure.mem_iff.1 γ.2]
  obtain ⟨n, v, hv, hvne⟩ :=
    exists_isVassilievOn_ne_of_dimSeparated (dimSeparated_pureBraidGroup m) hne hperm
  rw [Pure.mem_iff.1 β.2] at hv
  refine ⟨n, fun b => (v b : R), ?_, fun h' => hvne (Int.cast_injective h')⟩
  intro x hx hk
  rw [skeinExtension_eq_linExt]
  have h1 := linExt_comp_addMonoidHom (Int.castAddHom R) v (desingularize ℤ m x)
  simp only [Int.coe_castAddHom] at h1
  rw [h1, ← skeinExtension_eq_linExt, hv x hx hk, Int.cast_zero]

end CommRing

section Graded

variable (K : Type*) [CommRing K] (m n : ℕ)

/-- The term of degree `n` of the Magnus expansion, on the `n`-th power of the augmentation
ideal, as a linear map to the span of the diagrams with `n` chords. -/
noncomputable def magnusGraded :
    ↥((augmentationIdeal K ↥((endpointPerm m).ker) ^ n).restrictScalars K) →ₗ[K]
      ↥(HorizontalAlgebra.gradedPart K m n) :=
  LinearMap.codRestrict (HorizontalAlgebra.gradedPart K m n)
    ((component (HorizontalAlgebra.gradedPart K m) n ∘ₗ magnusLin K m) ∘ₗ
      ((augmentationIdeal K ↥((endpointPerm m).ker) ^ n).restrictScalars K).subtype)
    fun _ => component_mem n _

/-- The value of `CatLib.ArtinBraid.magnusGraded`. -/
lemma coe_magnusGraded
    (x : ↥((augmentationIdeal K ↥((endpointPerm m).ker) ^ n).restrictScalars K)) :
    (magnusGraded K m n x : HorizontalAlgebra K m) =
      component (HorizontalAlgebra.gradedPart K m) n (magnusLin K m x.val) :=
  rfl

/-- A surjective linear map induces a linear isomorphism from the quotient by its kernel, given
as any submodule equal to the kernel. -/
lemma exists_quotEquiv_of_ker_eq {F M W : Type*} [Ring F] [AddCommGroup M] [Module F M]
    [AddCommGroup W] [Module F W] {N' : Submodule F M} (L : M →ₗ[F] W)
    (hker : N' = LinearMap.ker L) (hsurj : Function.Surjective L) :
    ∃ e : (M ⧸ N') ≃ₗ[F] W, ∀ x : M, e (Submodule.Quotient.mk x) = L x :=
  ⟨(Submodule.quotEquivOfEq _ _ hker).trans (L.quotKerEquivOfSurjective hsurj), fun x => by
    rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]⟩

/-- The kernel of the term of degree `n` of the Magnus expansion on the `n`-th power of the
augmentation ideal is the `(n + 1)`-st power. -/
lemma ker_magnusGraded :
    ((augmentationIdeal K ↥((endpointPerm m).ker) ^ (n + 1)).restrictScalars K).submoduleOf
        ((augmentationIdeal K ↥((endpointPerm m).ker) ^ n).restrictScalars K) =
      LinearMap.ker (magnusGraded K m n) := by
  ext x
  have h1 : x ∈ ((augmentationIdeal K ↥((endpointPerm m).ker) ^ (n + 1)).restrictScalars K).submoduleOf
      ((augmentationIdeal K ↥((endpointPerm m).ker) ^ n).restrictScalars K) ↔
      x.val ∈ augPow K ↥((endpointPerm m).ker) (n + 1) := by
    rw [← augmentationIdeal_pow_restrictScalars]
    exact Iff.rfl
  rw [h1, LinearMap.mem_ker, ← Submodule.coe_eq_zero, coe_magnusGraded]
  constructor
  · intro hx
    exact mem_degreeGE.1 (magnusLin_mem_degreeGE K m hx) n (Nat.lt_succ_self n)
  · intro hx
    have hx' : x.val ∈ augPow K ↥((endpointPerm m).ker) n := by
      rw [← augmentationIdeal_pow_restrictScalars]
      exact x.2
    exact mem_augPow_succ_of_leading_eq_zero hx' hx

/-- The term of degree `n` of the Magnus expansion reaches every combination of diagrams with
`n` chords on the `n`-th power of the augmentation ideal. -/
lemma magnusGraded_surjective : Function.Surjective (magnusGraded K m n) := by
  intro D
  obtain ⟨x, hx, hxD⟩ := exists_leading_eq (k := K) D.2
  have hx' : x ∈ (augmentationIdeal K ↥((endpointPerm m).ker) ^ n).restrictScalars K := by
    rw [augmentationIdeal_pow_restrictScalars]
    exact hx
  exact ⟨⟨x, hx'⟩, Subtype.ext hxD⟩

/-- Taking the term of degree `n` of the Magnus expansion induces a linear isomorphism from the
`n`-th graded piece of the group algebra of the pure braid group onto the span of the diagrams
with `n` chords.  The inverse isomorphism is the canonical map `CatLib.ArtinBraid.diagramClass`. -/
theorem exists_gradedEquiv_magnus :
    ∃ e : (↥((augmentationIdeal K ↥((endpointPerm m).ker) ^ n).restrictScalars K) ⧸
          ((augmentationIdeal K ↥((endpointPerm m).ker) ^ (n + 1)).restrictScalars K).submoduleOf
            ((augmentationIdeal K ↥((endpointPerm m).ker) ^ n).restrictScalars K))
        ≃ₗ[K] ↥(HorizontalAlgebra.gradedPart K m n),
      (∀ x : ↥((augmentationIdeal K ↥((endpointPerm m).ker) ^ n).restrictScalars K),
        (e (Submodule.Quotient.mk x) : HorizontalAlgebra K m) =
          component (HorizontalAlgebra.gradedPart K m) n
            (Finsupp.linearCombination K (magnus K m) x.val.coeff)) ∧
      ∀ D : ↥(HorizontalAlgebra.gradedPart K m n), e.symm D = diagramClass K m n D := by
  obtain ⟨e, he⟩ := exists_quotEquiv_of_ker_eq (magnusGraded K m n) (ker_magnusGraded K m n)
    (magnusGraded_surjective K m n)
  refine ⟨e, fun x => ?_, fun D => ?_⟩
  · rw [he, coe_magnusGraded, magnusLin_apply]
  · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (diagramClass K m n D)
    rw [← hx, LinearEquiv.symm_apply_eq, he]
    apply Subtype.ext
    rw [coe_magnusGraded]
    exact (leading_eq_of_diagramClass_eq hx.symm).symm

end Graded

end CatLib.ArtinBraid

/-!
# Universal Vassiliev invariants of pure braids: the filtration and the factorization

For a universal Vassiliev invariant `Z` of pure braids, with coefficients in a commutative ring,
the linear extension of `Z` maps the `n`-th power of the augmentation ideal of the group algebra
into the series without terms of degree less than `n`, and its term of degree `n` there is that
of the Magnus expansion. It follows that `Z` detects the powers of the augmentation ideal, that
every series of chord diagrams is a value of the linear extension of `Z` up to terms of high
degree, that every Vassiliev invariant of pure braids factors through `Z`, and that `Z` is
injective when the ring of coefficients has characteristic zero.
-/

open MonoidAlgebra CatLib.GroupAlgebra CatLib.ChordDiagram GradedCompletion

namespace CatLib.ArtinBraid

namespace IsUniversalVassiliev

variable {k : Type*} [CommRing k] {m : ℕ}
  {Z : ↥((endpointPerm m).ker) → GradedCompletion (HorizontalAlgebra.gradedPart k m)}

/-- The linear extension of a universal Vassiliev invariant maps the `n`-th power of the
augmentation ideal into the series without terms of degree less than `n`. -/
theorem lin_mem_degreeGE (hZ : IsUniversalVassiliev Z) {n : ℕ}
    {x : MonoidAlgebra k ↥((endpointPerm m).ker)} (hx : x ∈ augPow k ↥((endpointPerm m).ker) n) :
    lin k Z x ∈ degreeGE (HorizontalAlgebra.gradedPart k m) n := by
  rw [← span_singular_eq_augPow k m n] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, hsn, hys⟩ := hy
    obtain ⟨x', hx', hlow, -⟩ := hZ s hs
    obtain rfl : x' = y :=
      MonoidAlgebra.mapDomain_injective Subtype.val_injective (hx'.trans hys.symm)
    exact mem_degreeGE.2 fun d hd => hlow d (hsn ▸ hd)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy

/-- On the `n`-th power of the augmentation ideal, the term of degree `n` of a universal
Vassiliev invariant is that of the Magnus expansion. -/
theorem component_lin_eq_leading (hZ : IsUniversalVassiliev Z) {n : ℕ}
    {x : MonoidAlgebra k ↥((endpointPerm m).ker)} (hx : x ∈ augPow k ↥((endpointPerm m).ker) n) :
    component (HorizontalAlgebra.gradedPart k m) n (lin k Z x) = leading k m n x := by
  rw [← span_singular_eq_augPow k m n] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, hsn, hys⟩ := hy
    obtain ⟨x', hx', -, hlead⟩ := hZ s hs
    obtain rfl : x' = y :=
      MonoidAlgebra.mapDomain_injective Subtype.val_injective (hx'.trans hys.symm)
    subst hsn
    rw [lin_apply, hlead, leading_eq_chordDiagram hs hys]
  | zero => rw [map_zero, map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
  | smul a y _ hy => rw [map_smul, map_smul, map_smul, hy]

/-- A universal Vassiliev invariant detects the powers of the augmentation ideal: an element of
the group algebra whose value has no terms of degree less than `n` lies in the `n`-th power. -/
theorem mem_augPow_of_lin_mem_degreeGE (hZ : IsUniversalVassiliev Z) {n : ℕ}
    {x : MonoidAlgebra k ↥((endpointPerm m).ker)}
    (hx : lin k Z x ∈ degreeGE (HorizontalAlgebra.gradedPart k m) n) :
    x ∈ augPow k ↥((endpointPerm m).ker) n := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih =>
    have hxn := ih (degreeGE_antitone _ (Nat.le_succ n) hx)
    refine mem_augPow_succ_of_leading_eq_zero hxn ?_
    rw [← hZ.component_lin_eq_leading hxn]
    exact mem_degreeGE.1 hx n (Nat.lt_succ_self n)

/-- Every series of chord diagrams is, up to terms of degree at least `n`, a value of the linear
extension of a universal Vassiliev invariant. -/
theorem exists_lin_sub_mem_degreeGE (hZ : IsUniversalVassiliev Z)
    (y : GradedCompletion (HorizontalAlgebra.gradedPart k m)) (n : ℕ) :
    ∃ x : MonoidAlgebra k ↥((endpointPerm m).ker),
      lin k Z x - y ∈ degreeGE (HorizontalAlgebra.gradedPart k m) n := by
  induction n with
  | zero => exact ⟨0, by rw [degreeGE_zero]; exact Submodule.mem_top⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨x', hx', hlead⟩ := exists_leading_eq (k := k)
      (component_mem (𝒜 := HorizontalAlgebra.gradedPart k m) n (lin k Z x - y))
    refine ⟨x - x', mem_degreeGE.2 fun d hd => ?_⟩
    have h1 : lin k Z (x - x') - y = (lin k Z x - y) - lin k Z x' := by
      rw [map_sub]
      abel
    rw [h1, map_sub]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hlt | rfl
    · rw [mem_degreeGE.1 hx d hlt, mem_degreeGE.1 (hZ.lin_mem_degreeGE hx') d hlt, sub_zero]
    · rw [hZ.component_lin_eq_leading hx', hlead, sub_self]

/-- Every Vassiliev invariant of pure braids of order at most `n`, with values in a module over
the ring of coefficients, is the composite of a universal Vassiliev invariant with a linear map
that vanishes on the series without terms of degree at most `n`. -/
theorem exists_linearMap_of_isVassilievOn (hZ : IsUniversalVassiliev Z)
    {V : Type*} [AddCommGroup V] [Module k V] {n : ℕ} {v : GroupOn m → V}
    (hv : IsVassilievOn (1 : Equiv.Perm (Fin m)) n v) :
    ∃ w : ↥(GradedCompletion (HorizontalAlgebra.gradedPart k m)) →ₗ[k] V,
      (∀ y ∈ degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1), w y = 0) ∧
        ∀ β : ↥((endpointPerm m).ker), v β = w (Z β) := by
  let Φ : MonoidAlgebra k ↥((endpointPerm m).ker) →ₗ[k]
      (↥(GradedCompletion (HorizontalAlgebra.gradedPart k m)) ⧸
        degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1)) :=
    (degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1)).mkQ ∘ₗ lin k Z
  let g : MonoidAlgebra k ↥((endpointPerm m).ker) →ₗ[k] V :=
    lin k (fun p : ↥((endpointPerm m).ker) => v p)
  have hker : LinearMap.ker Φ ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    exact lin_eq_zero_of_isVassilievOn k m hv (hZ.mem_augPow_of_lin_mem_degreeGE hx)
  have hsurj : Function.Surjective Φ := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨x, hx⟩ := hZ.exists_lin_sub_mem_degreeGE y (n + 1)
    exact ⟨x, (Submodule.Quotient.eq _).2 hx⟩
  let w' := ((LinearMap.ker Φ).liftQ g hker) ∘ₗ
    (Φ.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hw' : ∀ x, w' (Φ x) = g x := by
    intro x
    have h1 : (Φ.quotKerEquivOfSurjective hsurj).symm (Φ x) = (LinearMap.ker Φ).mkQ x := by
      rw [LinearEquiv.symm_apply_eq]
      exact (LinearMap.quotKerEquivOfSurjective_apply_mk Φ hsurj x).symm
    change ((LinearMap.ker Φ).liftQ g hker) ((Φ.quotKerEquivOfSurjective hsurj).symm (Φ x)) = g x
    rw [h1]
    rfl
  refine ⟨w' ∘ₗ (degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1)).mkQ, ?_, ?_⟩
  · intro y hy
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hy,
      map_zero]
  · intro β
    have h3 := hw' (single β 1)
    have h4 : Φ (single β 1) =
        (degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1)).mkQ (Z β) := by
      change (degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1)).mkQ
        (lin k Z (single β 1)) = _
      rw [lin_single, one_smul]
    have h5 : g (single β 1) = v β := by
      change lin k (fun p : ↥((endpointPerm m).ker) => v p) (single β 1) = v β
      rw [lin_single, one_smul]
    rw [LinearMap.comp_apply, ← h4, h3, h5]

/-- A universal Vassiliev invariant of pure braids, over a ring of coefficients of
characteristic zero, is injective. -/
theorem injective [CharZero k] (hZ : IsUniversalVassiliev Z) : Function.Injective Z := by
  intro β γ h
  by_contra hne
  have hg : γ⁻¹ * β ≠ 1 := fun h1 => hne (inv_mul_eq_one.1 h1).symm
  obtain ⟨d, v, hv, hvne⟩ := dimSeparated_pureBraidGroup m (γ⁻¹ * β) hg
  have h1 : single β (1 : k) - single γ 1 ∈ augPow k ↥((endpointPerm m).ker) d := by
    refine hZ.mem_augPow_of_lin_mem_degreeGE ?_
    rw [map_sub, lin_single, lin_single, one_smul, one_smul, h, sub_self]
    exact zero_mem _
  have h2 : single (γ⁻¹ * β) (1 : k) - 1 ∈ augPow k ↥((endpointPerm m).ker) d := by
    have h3 := mul_mem_augPow_left (single γ⁻¹ (1 : k)) h1
    rwa [mul_sub, single_mul_single, single_mul_single, inv_mul_cancel, mul_one, ← one_def]
      at h3
  have h4 := lin_intCast_eq_zero k hv h2
  rw [map_sub, lin_single, one_def, lin_single, one_smul, one_smul, sub_eq_zero] at h4
  exact hvne (Int.cast_injective h4)

end IsUniversalVassiliev

end CatLib.ArtinBraid
