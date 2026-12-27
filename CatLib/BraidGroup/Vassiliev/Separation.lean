/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/VassilievAugmentation, Braid/Vassiliev/Proofs.
-/
module

public import CatLib.GroupTheory.FreeGroup.MagnusOrder
public import CatLib.BraidGroup.Pure.Combing
public import CatLib.BraidGroup.Pure.Basic
public import CatLib.BraidGroup.Vassiliev.Basic
public import CatLib.GroupTheory.GroupAlgebra.AlmostDirect
public import CatLib.GroupTheory.GroupAlgebra.CosetFiltration

@[expose] public section

/-!
# Pure braids, the augmentation ideal and Vassiliev invariants

Lemmas that relate the Vassiliev invariants of braids to the powers of the augmentation ideal of
the group ring of the pure braid group.

* The pure braid groups are dimension separated (`CatLib.ArtinBraid.dimSeparated_pureBraidGroup`), by
  combing.
* The pure braid group is the normal closure of the squares of the Artin generators
  (`CatLib.ArtinBraid.pure_eq`).
* The desingularization of a singular braid with `d` double points is a braid times an element
  of the `d`-th power of the augmentation ideal (`CatLib.ArtinBraid.desingularize_mem_cosetFil`).
* The desingularizations of the singular braids with trivial permutation and `d` double points
  span the `d`-th power of the augmentation ideal (`CatLib.ArtinBraid.span_singular_eq_augPow`), so the
  Vassiliev invariants of pure braids of order at most `k` are the functions whose linear
  extension kills the `(k + 1)`-st power (`CatLib.ArtinBraid.isVassilievOn_one_iff_augPow`).
-/

/-!
## Pure braid groups are dimension separated

By combing, the pure braid group on `n + 1` strands is an almost direct product of a free group
and the pure braid group on `n` strands.  Free groups are dimension separated and the property
passes to almost direct products, so every non-trivial pure braid is told apart from the trivial
braid by an integer-valued function whose linear extension kills a power of the augmentation
ideal of the integral group ring of the pure braid group.
-/

open MonoidAlgebra CatLib.GroupAlgebra

namespace CatLib.GroupAlgebra

/-- The word coefficients separating free group elements via the Magnus expansion
are of finite type. A coefficient at a word of length `d` kills the `(d+1)`st
augmentation power. -/
theorem dimSeparated_freeGroup (α : Type*) : DimSeparated (FreeGroup α) := by
  intro g hg
  have hex : ∃ w : FreeMonoid α,
      FreeAlgebra.wordCoeffL ℤ w (FreeGroup.magnus ℤ α g).val ≠
        FreeAlgebra.wordCoeffL ℤ w (FreeGroup.magnus ℤ α 1).val := by
    by_contra! h
    exact hg (FreeGroup.magnus_injective ℤ α (Units.ext (FreeAlgebra.ext_wordCoeffL h)))
  obtain ⟨w, hw⟩ := hex
  let v : FreeGroup α → ℤ := fun x => FreeAlgebra.wordCoeffL ℤ w (FreeGroup.magnus ℤ α x).val
  refine ⟨w.length + 1, v, fun x hx => ?_, hw⟩
  have hlin : lin ℤ v x = FreeAlgebra.wordCoeffL ℤ w (FreeGroup.magnusAlg ℤ α x) := by
    clear hx
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single x r => rw [lin_single, FreeGroup.magnusAlg_single, map_smul]
  rw [hlin]
  exact FreeAlgebra.mem_degreeGE_iff.mp (FreeGroup.magnusAlg_mem_degreeGE ℤ α hx) w
    (Nat.lt_succ_self _)

end CatLib.GroupAlgebra

namespace CatLib.ArtinBraid

/-- Artin's action of a pure braid moves every element of the free group by an element of the
square of the augmentation ideal of its group ring. -/
lemma single_pureArtin_sub_single_mem_augPow_two (R : Type*) [CommRing R] {n : ℕ}
    (p : ↥((endpointPerm n).ker)) (x : FreeGroup (Fin n)) :
    single (pureArtin n p x) (1 : R) - single x 1 ∈ augPow R (FreeGroup (Fin n)) 2 := by
  refine single_apply_sub_single_mem_augPow_two R (pureArtin n p) (Set.range FreeGroup.of)
    (FreeGroup.closure_range_of _) ?_ x
  rintro _ ⟨i, rfl⟩
  exact pureArtin_conj p i

/-- The pure braid groups are dimension separated: every non-trivial pure braid is told apart
from the trivial braid by an integer-valued function whose linear extension kills a power of the
augmentation ideal. -/
theorem dimSeparated_pureBraidGroup (n : ℕ) : DimSeparated ↥((endpointPerm n).ker) := by
  induction n with
  | zero =>
    have h : Subsingleton (GroupOn 0) := subsingleton_of_le_one (Nat.zero_le 1)
    have : Subsingleton ↥((endpointPerm 0).ker) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact DimSeparated.of_subsingleton _
  | succ n ih =>
    exact DimSeparated.of_mulEquiv (combing n)
      (DimSeparated.semidirectProduct (pureArtin n) (single_pureArtin_sub_single_mem_augPow_two ℤ)
        (dimSeparated_freeGroup _) ih)

end CatLib.ArtinBraid

/-!
## Desingularization and the powers of the augmentation ideal of pure braids

The desingularization of a singular braid with `d` double points is a braid with the same
permutation times an element of the `d`-th power of the augmentation ideal of the integral group
ring of the pure braid group (`CatLib.ArtinBraid.desingularize_mem_cosetFil`).  Hence a function on pure
braids whose linear extension kills the `(k + 1)`-st power of that ideal gives, by transport to
the coset of a braid `β`, a Vassiliev invariant of order at most `k` of the braids with the
permutation of `β` (`CatLib.ArtinBraid.isVassilievOn_cosetExt`).
-/

open MonoidAlgebra CatLib.GroupAlgebra

namespace CatLib.ArtinBraid

open SingularBraidMonoid

variable {n : ℕ}

/-- The desingularization of a singular braid `x` is the product of a braid with the permutation
of `x` and an element of the power of the augmentation ideal of the group ring of the pure braid
group whose exponent is the number of double points of `x`. -/
theorem desingularize_mem_cosetFil (R : Type*) [CommRing R] (x : SingularBraidMonoid n) :
    ∃ β : GroupOn n, endpointPerm n β = SingularBraidMonoid.singularPerm n x ∧
      desingularize R n x ∈ cosetFil R ((endpointPerm n).ker) β x.doublePoints := by
  induction x using SingularBraidMonoid.induction_on with
  | one =>
    refine ⟨1, by simp, ?_⟩
    have h : (1 : SingularBraidMonoid n).doublePoints = 0 := by simp [doublePoints]
    rw [h, map_one]
    exact single_mem_cosetFil 1
  | braid b x ih =>
    obtain ⟨β, hβ, hx⟩ := ih
    refine ⟨b * β, by rw [map_mul, map_mul, hβ, singularPerm_ofBraid], ?_⟩
    rw [map_mul, doublePoints_mul, doublePoints_ofBraid, desingularize_ofBraid]
    exact mul_mem_cosetFil (single_mem_cosetFil b) hx
  | tau i x ih =>
    obtain ⟨β, hβ, hx⟩ := ih
    refine ⟨GroupOn.σ i * β, by rw [map_mul, map_mul, hβ, singularPerm_τ], ?_⟩
    rw [map_mul, doublePoints_mul, doublePoints_τ, desingularize_τ]
    refine mul_mem_cosetFil (single_sub_single_inv_mem_cosetFil ?_) hx
    rw [← pow_two]
    exact Pure.σ_sq_mem i

/-- The desingularization of a singular braid with trivial permutation is the image of an element
of the power of the augmentation ideal of the group ring of the pure braid group whose exponent
is the number of double points. -/
theorem exists_subgroupIncl_eq_desingularize (R : Type*) [CommRing R] {x : SingularBraidMonoid n}
    (hx : SingularBraidMonoid.singularPerm n x = 1) :
    ∃ y ∈ augPow R ↥((endpointPerm n).ker) x.doublePoints,
      desingularize R n x = subgroupIncl R ((endpointPerm n).ker) y := by
  obtain ⟨β, hβ, hmem⟩ := desingularize_mem_cosetFil R x
  have hβ' : (1 : GroupOn n)⁻¹ * β ∈ (endpointPerm n).ker := by
    rw [inv_one, one_mul, Pure.mem_iff, hβ, hx]
  obtain ⟨y, hy, hyz⟩ := cosetFil_of_mem hmem hβ'
  exact ⟨y, hy, by rw [hyz, ← one_def, one_mul]⟩

/-- A function on pure braids whose linear extension kills the `(k + 1)`-st power of the
augmentation ideal of the group ring of the pure braid group gives, by transport to the coset of
a braid `β`, a Vassiliev invariant of order at most `k` of the braids with the permutation of
`β`. -/
theorem isVassilievOn_cosetExt {A : Type*} [AddCommGroup A] {k : ℕ}
    {v : ↥((endpointPerm n).ker) → A}
    (hv : ∀ y ∈ augPow ℤ ↥((endpointPerm n).ker) (k + 1), lin ℤ v y = 0) (β : GroupOn n) :
    IsVassilievOn (endpointPerm n β) k (cosetExt ((endpointPerm n).ker) β v) := by
  intro x hx hk
  obtain ⟨γ, hγ, hmem⟩ := desingularize_mem_cosetFil ℤ x
  rw [skeinExtension_eq_linExt]
  refine linExt_cosetExt_eq_zero ((endpointPerm n).ker) hv hk (cosetFil_of_mem hmem ?_)
  rw [Pure.inv_mul_mem_iff, hγ, hx]

open Pointwise in
/-- The braids with the permutation of `b` form the left coset of `b` with respect to the pure
braid group. -/
theorem Pure.setOf_singularPerm_eq (b : GroupOn n) :
    {β : GroupOn n | endpointPerm n β = endpointPerm n b} =
      b • ((endpointPerm n).ker : Set (GroupOn n)) := by
  ext β
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe,
    Pure.inv_mul_mem_iff, Set.mem_ofPred_eq, eq_comm]

/-- Left multiplication by `b` is a bijection from the pure braids onto the braids with the
permutation of `b`. -/
theorem Pure.bijOn_mul_left (b : GroupOn n) :
    Set.BijOn (fun p : GroupOn n => b * p) ((endpointPerm n).ker : Set (GroupOn n))
      {β : GroupOn n | endpointPerm n β = endpointPerm n b} := by
  refine ⟨fun p hp => ?_, fun p _ q _ h => mul_left_cancel h, fun β hβ => ⟨b⁻¹ * β, ?_, ?_⟩⟩
  · rw [Set.mem_ofPred_eq, map_mul, Pure.mem_iff.1 hp, mul_one]
  · rw [SetLike.mem_coe, Pure.inv_mul_mem_iff]
    exact hβ.symm
  · exact mul_inv_cancel_left b β

/-- If the pure braid group is dimension separated, two different braids with the same
permutation take different values under an integer-valued Vassiliev invariant of their class. -/
theorem exists_isVassilievOn_ne_of_dimSeparated (h : DimSeparated ↥((endpointPerm n).ker))
    {β β' : GroupOn n} (hne : β ≠ β')
    (hperm : endpointPerm n β = endpointPerm n β') :
    ∃ (k : ℕ) (v : GroupOn n → ℤ),
      IsVassilievOn (endpointPerm n β) k v ∧ v β ≠ v β' := by
  have hmem : β⁻¹ * β' ∈ (endpointPerm n).ker := Pure.inv_mul_mem_iff.2 hperm
  have hp : (⟨β⁻¹ * β', hmem⟩ : ↥((endpointPerm n).ker)) ≠ 1 := by
    intro h1
    have h2 : β⁻¹ * β' = 1 := congrArg Subtype.val h1
    exact hne (inv_mul_eq_one.1 h2)
  obtain ⟨k, v, hv, hvne⟩ := h _ hp
  refine ⟨k, cosetExt ((endpointPerm n).ker) β v,
    isVassilievOn_cosetExt (fun y hy => hv y (augPow_antitone ℤ _ (Nat.le_succ k) hy)) β, ?_⟩
  have h1 : cosetExt ((endpointPerm n).ker) β v β' = v ⟨β⁻¹ * β', hmem⟩ := by
    have := cosetExt_mul ((endpointPerm n).ker) β v ⟨β⁻¹ * β', hmem⟩
    rwa [mul_inv_cancel_left] at this
  rw [cosetExt_self, h1]
  exact hvne.symm

end CatLib.ArtinBraid

/-!
## Vassiliev invariants of pure braids and powers of the augmentation ideal

The desingularizations of the singular braids with trivial permutation and `d` double points
span, inside the group ring of the braid group, the image of the `d`-th power of the
augmentation ideal of the group ring of the pure braid group
(`CatLib.ArtinBraid.subgroupIncl_mem_singularSpan` for one inclusion, `CatLib.ArtinBraid.desingularize_mem_cosetFil` for
the other; `CatLib.ArtinBraid.span_singular_eq_augPow` inside the group ring of the pure braid group).  Hence
a function on braids is a Vassiliev invariant of order at most `k` of pure braids if and only if
its linear extension kills the `(k + 1)`-st power of the augmentation ideal of the integral group
ring (`CatLib.ArtinBraid.isVassilievOn_one_iff_augPow`).
-/

open MonoidAlgebra CatLib.GroupAlgebra

namespace CatLib.ArtinBraid

open SingularBraidMonoid

variable {n : ℕ} (R : Type*) [CommRing R]

/-- The span, in the group ring of the braid group, of the desingularizations of the
singular braids with trivial permutation and `d` double points. -/
noncomputable def singularSpan (n d : ℕ) : Submodule R (MonoidAlgebra R (GroupOn n)) :=
  Submodule.span R {z | ∃ x : SingularBraidMonoid n,
    SingularBraidMonoid.singularPerm n x = 1 ∧ x.doublePoints = d ∧ z = desingularize R n x}

variable {R}

/-- The spans of desingularizations are multiplicative in the number of double points. -/
lemma mul_mem_singularSpan {d e : ℕ} {a b : MonoidAlgebra R (GroupOn n)}
    (ha : a ∈ singularSpan R n d) (hb : b ∈ singularSpan R n e) : a * b ∈ singularSpan R n (d + e) := by
  have h : singularSpan R n d * singularSpan R n e ≤ singularSpan R n (d + e) := by
    rw [singularSpan, singularSpan, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ⟨x, hx, rfl, rfl⟩, b, ⟨y, hy, rfl, rfl⟩, rfl⟩
    exact Submodule.subset_span
      ⟨x * y, by rw [map_mul, hx, hy, mul_one], doublePoints_mul x y, (map_mul _ x y).symm⟩
  exact h (Submodule.mul_mem_mul ha hb)

/-- A pure braid lies in the span attached to no double point. -/
lemma single_mem_singularSpan {p : GroupOn n} (hp : p ∈ (endpointPerm n).ker) :
    single p (1 : R) ∈ singularSpan R n 0 := by
  refine Submodule.subset_span ⟨ofBraid n p, ?_, doublePoints_ofBraid p, ?_⟩
  · rw [singularPerm_ofBraid]
    exact Pure.mem_iff.1 hp
  · rw [desingularize_ofBraid]

/-- The spans of desingularizations are stable under left multiplication by pure braids. -/
lemma single_mul_mem_singularSpan {p : GroupOn n} (hp : p ∈ (endpointPerm n).ker) {d : ℕ}
    {z : MonoidAlgebra R (GroupOn n)} (hz : z ∈ singularSpan R n d) :
    single p (1 : R) * z ∈ singularSpan R n d := by
  have h := mul_mem_singularSpan (single_mem_singularSpan hp) hz
  rwa [zero_add] at h

/-- The spans of desingularizations are stable under conjugation by braids. -/
lemma conj_mem_singularSpan (g : GroupOn n) {d : ℕ} {z : MonoidAlgebra R (GroupOn n)}
    (hz : z ∈ singularSpan R n d) :
    single g (1 : R) * z * single g⁻¹ (1 : R) ∈ singularSpan R n d := by
  have h : singularSpan R n d ≤ (singularSpan R n d).comap
      ((LinearMap.mulLeft R (single g (1 : R))).comp
        (LinearMap.mulRight R (single g⁻¹ (1 : R)))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl, rfl⟩
    refine Submodule.subset_span ⟨ofBraid n g * x * ofBraid n g⁻¹, ?_, ?_, ?_⟩
    · rw [map_mul, map_mul, hx, mul_one, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    · rw [doublePoints_mul, doublePoints_mul, doublePoints_ofBraid, doublePoints_ofBraid,
        zero_add, add_zero]
    · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [map_mul, map_mul, desingularize_ofBraid, desingularize_ofBraid, mul_assoc]
  have h' := h hz
  simp only [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at h'
  rwa [mul_assoc]

/-- The pure braids `p` for which `p - 1` is a combination of desingularizations of singular
braids with trivial permutation and one double point. -/
noncomputable def singularSubgroup (R : Type*) [CommRing R] (n : ℕ) : Subgroup (GroupOn n) where
  carrier := {p | p ∈ (endpointPerm n).ker ∧ single p (1 : R) - 1 ∈ singularSpan R n 1}
  one_mem' := by
    refine ⟨one_mem _, ?_⟩
    rw [← one_def, sub_self]
    exact zero_mem _
  mul_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨mul_mem hp hq, ?_⟩
    have h : single (p * q) (1 : R) - 1 =
        single p (1 : R) * (single q (1 : R) - 1) + (single p (1 : R) - 1) := by
      rw [mul_sub, single_mul_single, mul_one, mul_one]
      abel
    rw [h]
    exact add_mem (single_mul_mem_singularSpan hp hq') hp'
  inv_mem' := by
    rintro p ⟨hp, hp'⟩
    refine ⟨inv_mem hp, ?_⟩
    have h : single p⁻¹ (1 : R) - 1 = -(single p⁻¹ (1 : R) * (single p (1 : R) - 1)) := by
      rw [mul_sub, single_mul_single, inv_mul_cancel, mul_one, mul_one, one_def]
      abel
    rw [h]
    exact neg_mem (single_mul_mem_singularSpan (inv_mem hp) hp')

/-- The subgroup `CatLib.ArtinBraid.singularSubgroup` is normal. -/
lemma singularSubgroup_normal (R : Type*) [CommRing R] (n : ℕ) :
    (singularSubgroup R n).Normal := by
  refine ⟨fun p hp g => ⟨(inferInstance : (endpointPerm n).ker.Normal).conj_mem p hp.1 g, ?_⟩⟩
  have h : single (g * p * g⁻¹) (1 : R) - 1 =
      single g (1 : R) * (single p (1 : R) - 1) * single g⁻¹ (1 : R) := by
    rw [mul_sub, sub_mul, single_mul_single, single_mul_single, mul_one, mul_one, mul_one,
      single_mul_single, mul_one, mul_inv_cancel, one_def]
  rw [h]
  exact conj_mem_singularSpan g hp.2

/-- The square of a generator lies in `CatLib.ArtinBraid.singularSubgroup`. -/
lemma σ_sq_mem_singularSubgroup (i : Fin (n - 1)) :
    GroupOn.σ i ^ 2 ∈ singularSubgroup R n := by
  refine ⟨Pure.σ_sq_mem i, Submodule.subset_span ⟨ofBraid n (GroupOn.σ i) * τ i,
    ?_, ?_, ?_⟩⟩
  · rw [map_mul, singularPerm_ofBraid, singularPerm_τ, ← map_mul, ← pow_two, Pure.mem_iff.mp (Pure.σ_sq_mem i)]
  · rw [doublePoints_mul, doublePoints_ofBraid, doublePoints_τ]
  · rw [map_mul, desingularize_ofBraid, desingularize_τ, mul_sub, single_mul_single,
      single_mul_single, mul_one, mul_inv_cancel, pow_two, one_def]

/-- For every pure braid `p`, the element `p - 1` is a combination of desingularizations of
singular braids with trivial permutation and one double point. -/
lemma single_sub_one_mem_singularSpan {p : GroupOn n} (hp : p ∈ (endpointPerm n).ker) :
    single p (1 : R) - 1 ∈ singularSpan R n 1 := by
  have hn := singularSubgroup_normal R n
  have hle : (endpointPerm n).ker ≤ singularSubgroup R n := by
    rw [pure_eq]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact σ_sq_mem_singularSubgroup i
  exact (hle hp).2

/-- The image in the group ring of the braid group of the `d`-th power of the augmentation ideal
of the group ring of the pure braid group is spanned by desingularizations of singular braids
with trivial permutation and `d` double points. -/
theorem subgroupIncl_mem_singularSpan {d : ℕ} {y : MonoidAlgebra R ↥((endpointPerm n).ker)}
    (hy : y ∈ augPow R ↥((endpointPerm n).ker) d) :
    subgroupIncl R ((endpointPerm n).ker) y ∈ singularSpan R n d := by
  induction d generalizing y with
  | zero =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add y z hy' hz' =>
      rw [map_add]
      exact add_mem (hy' Submodule.mem_top) (hz' Submodule.mem_top)
    | single p c =>
      have h : subgroupIncl R ((endpointPerm n).ker) (single p c) =
          c • single (p : GroupOn n) (1 : R) := by
        rw [subgroupIncl_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h]
      exact Submodule.smul_mem _ _ (single_mem_singularSpan p.2)
  | succ d ih =>
    rw [augPow_succ] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      have ha' : subgroupIncl R ((endpointPerm n).ker) a ∈ singularSpan R n 1 := by
        rw [augSub_eq_span] at ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨p, rfl⟩
          rw [map_sub, map_one, subgroupIncl_single]
          exact single_sub_one_mem_singularSpan p.2
        · rw [map_zero]; exact zero_mem _
        · intro x y _ _ hx hy
          rw [map_add]
          exact add_mem hx hy
        · intro c x _ hx
          rw [map_smul]
          exact Submodule.smul_mem _ _ hx
      have h := mul_mem_singularSpan ha' (ih hb)
      rwa [← map_mul, add_comm] at h
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb

/-- The singular braids with trivial permutation and `d` double points, read in the group ring
of the pure braid group, span the `d`-th power of its augmentation ideal. -/
theorem span_singular_eq_augPow (R : Type*) [CommRing R] (n d : ℕ) :
    Submodule.span R {x : MonoidAlgebra R ↥((endpointPerm n).ker) |
        ∃ s : SingularBraidMonoid n, SingularBraidMonoid.singularPerm n s = 1 ∧ s.doublePoints = d ∧
          MonoidAlgebra.mapDomain Subtype.val x = desingularize R n s} =
      augPow R ↥((endpointPerm n).ker) d := by
  have hinj : Function.Injective (subgroupIncl R ((endpointPerm n).ker)) :=
    MonoidAlgebra.mapDomain_injective Subtype.val_injective
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro x ⟨s, hs, rfl, hx⟩
    obtain ⟨y, hy, hyz⟩ := exists_subgroupIncl_eq_desingularize R hs
    have hxy : x = y := hinj (hx.trans hyz)
    rw [hxy]
    exact hy
  · intro y hy
    have hle : singularSpan R n d ≤ (Submodule.span R {x : MonoidAlgebra R ↥((endpointPerm n).ker) |
        ∃ s : SingularBraidMonoid n, SingularBraidMonoid.singularPerm n s = 1 ∧ s.doublePoints = d ∧
          MonoidAlgebra.mapDomain Subtype.val x = desingularize R n s}).map
        (subgroupIncl R ((endpointPerm n).ker)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, hs, rfl, rfl⟩
      obtain ⟨z, _, hz⟩ := exists_subgroupIncl_eq_desingularize R hs
      exact ⟨z, Submodule.subset_span ⟨s, hs, rfl, hz.symm⟩, hz.symm⟩
    obtain ⟨x, hx, hxy⟩ := hle (subgroupIncl_mem_singularSpan hy)
    have hxy' : x = y := hinj hxy
    rwa [← hxy']

/-- A function on braids is a Vassiliev invariant of order at most `k` of pure braids if and only
if its linear extension kills the `(k + 1)`-st power of the augmentation ideal of the integral
group ring of the pure braid group. -/
theorem isVassilievOn_one_iff_augPow {A : Type*} [AddCommGroup A] (k : ℕ)
    (v : GroupOn n → A) :
    IsVassilievOn (1 : Equiv.Perm (Fin n)) k v ↔
      ∀ y ∈ augPow ℤ ↥((endpointPerm n).ker) (k + 1),
        lin ℤ v (subgroupIncl ℤ ((endpointPerm n).ker) y) = 0 := by
  constructor
  · intro h y hy
    have hmem := subgroupIncl_mem_singularSpan (R := ℤ) hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨x, hx, hd, rfl⟩
      rw [← skeinExtension_eq_linExt]
      exact h x hx (by omega)
    · exact map_zero _
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro c a _ ha
      rw [map_smul, ha, smul_zero]
  · intro h x hx hk
    obtain ⟨y, hy, hyz⟩ := exists_subgroupIncl_eq_desingularize ℤ hx
    rw [skeinExtension_eq_linExt, hyz]
    exact h y (augPow_antitone ℤ _ hk hy)

end CatLib.ArtinBraid

/-!
# Vassiliev invariants separate braids: proof

The desingularization of a singular braid with `d` double points is a braid times an element of
the `d`-th power of the augmentation ideal of the integral group ring of the pure braid group.
By combing, the pure braid groups are iterated almost direct products of free groups, so each
non-trivial pure braid is told apart from `1` by an integer-valued function that kills a power of
that ideal; transported to a coset of the pure braid group, such a function is a Vassiliev
invariant of the corresponding permutation class.
-/

universe u

open Pointwise CatLib.GroupAlgebra

namespace CatLib.ArtinBraid

/-- Vassiliev invariants separate braids.

Route: the identification of the Vassiliev invariants of the class `b P_m` with those of the pure
braids under `p ↦ b p` is `CatLib.ArtinBraid.isVassilievOn_singularPerm_iff`; the coset description is
`CatLib.ArtinBraid.Pure.setOf_singularPerm_eq` and `CatLib.ArtinBraid.Pure.bijOn_mul_left`. The separation
of pure braids follows the book's chain of §12.3.1–12.3.2: singular braids with `k` double points
lie in the `k`-th power of the augmentation ideal of `ℤ[P_m]` (`CatLib.ArtinBraid.desingularize_mem_cosetFil`,
in the form needed for all permutation classes); combing `P_{n+1} ≅ F_n ⋊ P_n`
(`CatLib.ArtinBraid.combing`); the lemma that this semidirect product is almost direct
(`CatLib.ArtinBraid.pureArtin_conj`, `CatLib.ArtinBraid.single_pureArtin_sub_single_mem_augPow_two`); the description of
the powers of the augmentation ideal of an almost direct product of §12.1.7
(`CatLib.GroupAlgebra.augPow_le_fil`, `CatLib.GroupAlgebra.leftRetraction_mem_augPow`); and the corollary of
§12.2.1 that Vassiliev invariants distinguish the elements of a free group
(`CatLib.GroupAlgebra.dimSeparated_freeGroup`). They are assembled in
`CatLib.ArtinBraid.dimSeparated_pureBraidGroup` and `CatLib.ArtinBraid.exists_isVassilievOn_ne_of_dimSeparated`.
The free group case follows by extracting a finite-degree word coefficient of the Magnus expansion.
-/
theorem vassiliev_invariants_separate_braids (m : ℕ) :
    (∀ b : GroupOn m,
      {β : GroupOn m | endpointPerm m β = endpointPerm m b} =
        b • ((endpointPerm m).ker : Set (GroupOn m))) ∧
    (∀ b : GroupOn m,
      Set.BijOn (fun p : GroupOn m => b * p) ((endpointPerm m).ker : Set (GroupOn m))
        {β : GroupOn m | endpointPerm m β = endpointPerm m b}) ∧
    (∀ (b : GroupOn m) (k : ℕ) (A : Type u) [AddCommGroup A] (v : GroupOn m → A),
      IsVassilievOn (endpointPerm m b) k v ↔
        IsVassilievOn (1 : Equiv.Perm (Fin m)) k fun p : GroupOn m => v (b * p)) ∧
    (∀ β β' : GroupOn m, β ≠ β' → endpointPerm m β = endpointPerm m β' →
      ∃ (k : ℕ) (v : GroupOn m → ℤ),
        IsVassilievOn (endpointPerm m β) k v ∧ v β ≠ v β') ∧
    ∀ p p' : GroupOn m, p ∈ (endpointPerm m).ker → p' ∈ (endpointPerm m).ker → p ≠ p' →
      ∃ (k : ℕ) (v : GroupOn m → ℤ),
        IsVassilievOn (1 : Equiv.Perm (Fin m)) k v ∧ v p ≠ v p' := by
  refine ⟨Pure.setOf_singularPerm_eq, Pure.bijOn_mul_left,
    fun b k A _ v => isVassilievOn_singularPerm_iff b k v,
    fun β β' hne hperm =>
      exists_isVassilievOn_ne_of_dimSeparated (dimSeparated_pureBraidGroup m) hne hperm,
    fun p p' hp hp' hne => ?_⟩
  have hperm : endpointPerm m p = endpointPerm m p' := by
    rw [Pure.mem_iff.1 hp, Pure.mem_iff.1 hp']
  obtain ⟨k, v, hv, hvne⟩ :=
    exists_isVassilievOn_ne_of_dimSeparated (dimSeparated_pureBraidGroup m) hne hperm
  rw [Pure.mem_iff.1 hp] at hv
  exact ⟨k, v, hv, hvne⟩

end CatLib.ArtinBraid
