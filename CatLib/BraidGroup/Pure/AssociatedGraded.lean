/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Magnus/Canonical.
-/
module

public import CatLib.BraidGroup.Pure.Magnus
public import CatLib.BraidGroup.Vassiliev.Basic
public import CatLib.LieTheory.DrinfeldKohno.Combed
public import CatLib.GroupTheory.GroupAlgebra.AssociatedGraded
public import CatLib.GroupTheory.GroupAlgebra.CosetFiltration
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# The canonical map from horizontal chord diagrams to the associated graded ring

Let `I` be the augmentation ideal of the group algebra of the pure braid group `P_n`. The
classes in `I / I ^ 2` of the elements `A s t - 1` satisfy the relations of the algebra of
horizontal chord diagrams in the associated graded ring of the group algebra: conjugation by
a braid permutes these classes as its permutation permutes the indices, which reduces each
relation to one instance, and the instances hold because `σ 0 ^ 2` commutes with `σ 2 ^ 2`
and with `A 0 2 * A 1 2`. This gives the canonical algebra map
`CatLib.ArtinBraid.canonical k n : A_h(n) → gr k[P_n]`, which takes a diagram with `d` chords to the
class of an element of `I ^ d` and is onto the classes of the elements of `I ^ d`.
-/

namespace CatLib.ArtinBraid

open GroupOn Combing CatLib.ChordDiagram CatLib.GroupAlgebra MonoidAlgebra

variable {n : ℕ}

namespace Combing

/-- In the braid group, `A 0 1` commutes with the product `A 0 2 * A 1 2`. -/
theorem commute_A_zero_one (h : 2 < n) :
    Commute (Pure.A (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)
      (Pure.A (⟨0, by omega⟩ : Fin n) ⟨2, h⟩ *
        Pure.A (⟨1, by omega⟩ : Fin n) ⟨2, h⟩) := by
  rw [A_eq_pureGen 0 0 rfl rfl, A_eq_pureGen 0 1 rfl rfl, A_eq_pureGen 1 0 rfl rfl,
    pureGen_succ, pureGen_zero, pureGen_zero]
  have hb := adjacent_braid n 0 (by omega)
  simp only [Nat.zero_add] at hb ⊢
  have h0 : Commute (adjacent n 0) (adjacent n 1 * (adjacent n 0 * adjacent n 0) * (adjacent n 1)⁻¹ *
      (adjacent n 1 * adjacent n 1)) := by
    change adjacent n 0 * (adjacent n 1 * (adjacent n 0 * adjacent n 0) * (adjacent n 1)⁻¹ * (adjacent n 1 * adjacent n 1)) =
      adjacent n 1 * (adjacent n 0 * adjacent n 0) * (adjacent n 1)⁻¹ * (adjacent n 1 * adjacent n 1) * adjacent n 0
    calc adjacent n 0 * (adjacent n 1 * (adjacent n 0 * adjacent n 0) * (adjacent n 1)⁻¹ * (adjacent n 1 * adjacent n 1))
        = (adjacent n 0 * adjacent n 1 * adjacent n 0) * adjacent n 0 * adjacent n 1 := by group
      _ = adjacent n 1 * adjacent n 0 * (adjacent n 1 * adjacent n 0 * adjacent n 1) := by rw [hb]; group
      _ = adjacent n 1 * adjacent n 0 * (adjacent n 0 * adjacent n 1 * adjacent n 0) := by rw [hb]
      _ = _ := by group
  exact h0.mul_left h0

/-- In the braid group, `A 0 1` commutes with `A 2 3`. -/
theorem commute_A_zero_one_two_three (h : 3 < n) :
    Commute (Pure.A (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)
      (Pure.A (⟨2, by omega⟩ : Fin n) ⟨3, h⟩) := by
  rw [A_eq_pureGen 0 0 rfl rfl, A_eq_pureGen 2 0 rfl rfl, pureGen_zero, pureGen_zero]
  have h0 : Commute (adjacent n 0) (adjacent n 2) := adjacent_far n 0 2 (by omega)
  exact (h0.mul_right h0).mul_left (h0.mul_right h0)

/-- Three distinct strands are the images of the first three strands under the permutation of
some braid. -/
theorem exists_endpointPerm_eq_three {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h : 2 < n) : ∃ β : GroupOn n, endpointPerm n β ⟨0, by omega⟩ = i ∧
      endpointPerm n β ⟨1, by omega⟩ = j ∧ endpointPerm n β ⟨2, h⟩ = l := by
  have hf : Function.Injective ![(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩, ⟨2, h⟩] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]
  have hg : Function.Injective ![i, j, l] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij, hil, hjl, hij.symm, hil.symm, hjl.symm]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ _ hf hg
  obtain ⟨β, rfl⟩ := endpointPerm_surjective n π
  exact ⟨β, hπ 0, hπ 1, hπ 2⟩

/-- Four distinct strands are the images of the first four strands under the permutation of
some braid. -/
theorem exists_endpointPerm_eq_four {i j l m : Fin n} (hij : i ≠ j) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) (h : 3 < n) :
    ∃ β : GroupOn n, endpointPerm n β ⟨0, by omega⟩ = i ∧ endpointPerm n β ⟨1, by omega⟩ = j ∧
      endpointPerm n β ⟨2, by omega⟩ = l ∧ endpointPerm n β ⟨3, h⟩ = m := by
  have hf : Function.Injective
      ![(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, h⟩] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]
  have hg : Function.Injective ![i, j, l, m] := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hij, hil, him, hjl, hjm, hlm, hij.symm, hil.symm, him.symm, hjl.symm, hjm.symm,
        hlm.symm]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ _ hf hg
  obtain ⟨β, rfl⟩ := endpointPerm_surjective n π
  exact ⟨β, hπ 0, hπ 1, hπ 2, hπ 3⟩

end Combing

variable (k : Type*) [CommRing k]

/-- The class of `A s t - 1` in degree one of the associated graded ring of the group algebra
of the pure braid group. -/
noncomputable def tau (s t : Fin n) : Gr k ↥((endpointPerm n).ker) :=
  gen k ↥((endpointPerm n).ker) ⟨Pure.A s t, Pure.A_mem s t⟩

variable {k}

/-- The class of `A s t - 1` does not depend on the order of the two strands. -/
theorem tau_symm (s t : Fin n) : tau k s t = tau k t s := by
  unfold tau
  congr 2
  exact Pure.A_symm s t

/-- The class of a conjugate of `A s t` by a braid is the class of the generator whose indices
are moved by the permutation of the braid. -/
theorem gen_conj_A (β : GroupOn n) (s t : Fin n) :
    gen k ↥((endpointPerm n).ker) ⟨β * Pure.A s t * β⁻¹,
        ((inferInstance : (endpointPerm n).ker.Normal)).conj_mem _ (Pure.A_mem s t) β⟩ =
      tau k (endpointPerm n β s) (endpointPerm n β t) := by
  obtain ⟨q, hq, e⟩ := exists_conj_A β s t
  have h : (⟨β * Pure.A s t * β⁻¹,
      ((inferInstance : (endpointPerm n).ker.Normal)).conj_mem _ (Pure.A_mem s t) β⟩ :
        ↥((endpointPerm n).ker)) =
      ⟨q, hq⟩ * ⟨Pure.A (endpointPerm n β s) (endpointPerm n β t), Pure.A_mem _ _⟩ *
        ⟨q, hq⟩⁻¹ := Subtype.ext e
  rw [h, gen_conj, tau]

/-- The four-term relation in the associated graded ring. -/
theorem tau_mul_add {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    tau k i j * (tau k i l + tau k j l) = (tau k i l + tau k j l) * tau k i j := by
  have h : 2 < n := by
    have := Finset.card_le_univ ({i, j, l} : Finset (Fin n))
    rw [Finset.card_insert_of_notMem (by simp [hij, hil]),
      Finset.card_insert_of_notMem (by simp [hjl]), Finset.card_singleton,
      Fintype.card_fin] at this
    omega
  obtain ⟨β, h0, h1, h2⟩ := exists_endpointPerm_eq_three hij hil hjl h
  have hc := commute_A_zero_one (n := n) h
  have hN := (inferInstance : (endpointPerm n).ker.Normal)
  have e1 := gen_conj_A (k := k) β (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
  have e2 := gen_conj_A (k := k) β (⟨0, by omega⟩ : Fin n) ⟨2, h⟩
  have e3 := gen_conj_A (k := k) β (⟨1, by omega⟩ : Fin n) ⟨2, h⟩
  rw [h0, h1] at e1
  rw [h0, h2] at e2
  rw [h1, h2] at e3
  rw [← e1, ← e2, ← e3, ← gen_mul]
  refine (commute_gen ?_).eq
  change _ * _ = _ * _
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul]
  calc β * Pure.A ⟨0, _⟩ ⟨1, _⟩ * β⁻¹ * (β * Pure.A ⟨0, _⟩ ⟨2, _⟩ * β⁻¹ *
        (β * Pure.A ⟨1, _⟩ ⟨2, _⟩ * β⁻¹))
      = β * (Pure.A ⟨0, _⟩ ⟨1, _⟩ * (Pure.A ⟨0, _⟩ ⟨2, _⟩ *
        Pure.A ⟨1, _⟩ ⟨2, _⟩)) * β⁻¹ := by group
    _ = β * (Pure.A ⟨0, _⟩ ⟨2, _⟩ * Pure.A ⟨1, _⟩ ⟨2, _⟩ *
        Pure.A ⟨0, _⟩ ⟨1, _⟩) * β⁻¹ := by rw [hc.eq]
    _ = _ := by group

/-- Classes with disjoint pairs of indices commute in the associated graded ring. -/
theorem tau_mul_tau_of_disjoint {i j l m : Fin n} (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l)
    (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    tau k i j * tau k l m = tau k l m * tau k i j := by
  have h : 3 < n := by
    have := Finset.card_le_univ ({i, j, l, m} : Finset (Fin n))
    rw [Finset.card_insert_of_notMem (by simp [hij, hil, him]),
      Finset.card_insert_of_notMem (by simp [hjl, hjm]),
      Finset.card_insert_of_notMem (by simp [hlm]), Finset.card_singleton,
      Fintype.card_fin] at this
    omega
  obtain ⟨β, h0, h1, h2, h3⟩ := exists_endpointPerm_eq_four hij hil him hjl hjm hlm h
  have hc := commute_A_zero_one_two_three (n := n) h
  have e1 := gen_conj_A (k := k) β (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
  have e2 := gen_conj_A (k := k) β (⟨2, by omega⟩ : Fin n) ⟨3, h⟩
  rw [h0, h1] at e1
  rw [h2, h3] at e2
  rw [← e1, ← e2]
  refine (commute_gen ?_).eq
  change _ * _ = _ * _
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul]
  calc β * Pure.A ⟨0, _⟩ ⟨1, _⟩ * β⁻¹ * (β * Pure.A ⟨2, _⟩ ⟨3, _⟩ * β⁻¹)
      = β * (Pure.A ⟨0, _⟩ ⟨1, _⟩ * Pure.A ⟨2, _⟩ ⟨3, _⟩) * β⁻¹ := by group
    _ = β * (Pure.A ⟨2, _⟩ ⟨3, _⟩ * Pure.A ⟨0, _⟩ ⟨1, _⟩) * β⁻¹ := by
      rw [hc.eq]
    _ = _ := by group

variable (k) in
/-- The class in degree one attached to a chord: the class of `A s t - 1` for the chord joining
the strands `s` and `t`. -/
noncomputable def tauChord (c : Chord n) : Gr k ↥((endpointPerm n).ker) :=
  Sym2.lift ⟨fun s t => tau k s t, tau_symm⟩ c.1

/-- The class attached to the chord joining the strands `i` and `j` is `tau k i j`. -/
@[simp]
theorem tauChord_mk (i j : Fin n) (h : i ≠ j) : tauChord k (Chord.mk i j h) = tau k i j :=
  rfl

/-- The canonical map from the algebra of horizontal chord diagrams on `n` strands to the
associated graded ring of the group algebra of the pure braid group: the chord joining the
strands `s` and `t` goes to the class of `A s t - 1`. -/
noncomputable def canonical (k : Type*) [CommRing k] (n : ℕ) :
    HorizontalAlgebra k n →ₐ[k] Gr k ↥((endpointPerm n).ker) :=
  HorizontalAlgebra.lift (tauChord k)
    (fun _ _ _ hij hil hjl => by
      simp only [tauChord_mk]
      exact tau_mul_add hij hil hjl)
    (fun _ _ _ _ hij hlm hil him hjl hjm => by
      simp only [tauChord_mk]
      exact tau_mul_tau_of_disjoint hij hlm hil him hjl hjm)

/-- The canonical map sends the generator of a chord to the class attached to that chord. -/
@[simp]
theorem canonical_ι (c : Chord n) : canonical k n (HorizontalAlgebra.ι k c) = tauChord k c :=
  HorizontalAlgebra.lift_ι _ _ _ _

/-- The canonical map sends the chord joining the strands `i` and `j` to the class of
`A i j - 1`. -/
@[simp]
theorem canonical_chord (i j : Fin n) (h : i ≠ j) :
    canonical k n (HorizontalAlgebra.chord k i j h) = tau k i j :=
  canonical_ι _

variable (k) in
/-- The element `A s t - 1` of the group algebra of the pure braid group attached to the chord
joining the strands `s` and `t`: the resolution of a singular pure braid with one double point
between these strands. -/
noncomputable def chordResolution (c : Chord n) : MonoidAlgebra k ↥((endpointPerm n).ker) :=
  Sym2.lift ⟨fun s t => single (⟨Pure.A s t, Pure.A_mem s t⟩ :
    ↥((endpointPerm n).ker)) (1 : k) - 1, fun s t =>
      congrArg (fun g : ↥((endpointPerm n).ker) => single g (1 : k) - 1)
        (Subtype.ext (Pure.A_symm s t))⟩ c.1

/-- The resolution of the chord joining the strands `i` and `j` is `A i j - 1`. -/
@[simp]
theorem chordResolution_mk (i j : Fin n) (h : i ≠ j) :
    chordResolution k (Chord.mk i j h) =
      single (⟨Pure.A i j, Pure.A_mem i j⟩ : ↥((endpointPerm n).ker)) (1 : k) -
        1 :=
  rfl

/-- The resolution of a chord lies in the augmentation ideal. -/
theorem chordResolution_mem (c : Chord n) :
    chordResolution k c ∈ augPow k ↥((endpointPerm n).ker) 1 := by
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
  rw [chordResolution_mk, augPow_one]
  exact single_sub_one_mem _

/-- The class attached to a chord is the class of its resolution. -/
theorem tauChord_eq_cls (c : Chord n) :
    tauChord k c = cls k ↥((endpointPerm n).ker) 1 ⟨chordResolution k c, chordResolution_mem c⟩ := by
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
  rfl

variable (k) in
/-- The product of the elements `A s t - 1` attached to the chords of a word: the resolution of
a singular pure braid with one double point for each chord. -/
noncomputable def wordResolution (w : List (Chord n)) : MonoidAlgebra k ↥((endpointPerm n).ker) :=
  (w.map (chordResolution k)).prod

/-- The resolution of the empty word is `1`. -/
@[simp]
theorem wordResolution_nil : wordResolution k ([] : List (Chord n)) = 1 :=
  rfl

/-- The resolution of a word is the resolution of its first chord times the resolution of
the rest. -/
@[simp]
theorem wordResolution_cons (c : Chord n) (w : List (Chord n)) :
    wordResolution k (c :: w) = chordResolution k c * wordResolution k w := by
  rw [wordResolution, List.map_cons, List.prod_cons, wordResolution]

/-- The resolution of a concatenation of words is the product of the resolutions. -/
theorem wordResolution_append (v w : List (Chord n)) :
    wordResolution k (v ++ w) = wordResolution k v * wordResolution k w := by
  rw [wordResolution, List.map_append, List.prod_append, wordResolution, wordResolution]

/-- The resolution of a word with `d` chords lies in the `d`-th power of the augmentation
ideal. -/
theorem wordResolution_mem (w : List (Chord n)) :
    wordResolution k w ∈ augPow k ↥((endpointPerm n).ker) w.length := by
  induction w with
  | nil => exact Submodule.mem_top
  | cons c w ih =>
    rw [wordResolution_cons, List.length_cons]
    have h := mul_mem_augPow_add (chordResolution_mem (k := k) c) ih
    rwa [Nat.add_comm] at h

/-- The canonical map takes the diagram of a word to the class of the resolution of the
word. -/
theorem canonical_ofWord (w : List (Chord n)) :
    canonical k n (HorizontalAlgebra.ofWord k w) =
      cls k ↥((endpointPerm n).ker) w.length ⟨wordResolution k w, wordResolution_mem w⟩ := by
  induction w with
  | nil =>
    rw [HorizontalAlgebra.ofWord_nil, map_one]
    exact cls_zero_one.symm
  | cons c w ih =>
    rw [HorizontalAlgebra.ofWord_cons, map_mul, canonical_ι, ih, tauChord_eq_cls,
      ← cls_succ w.length _ _ (chordResolution_mem c) (wordResolution_mem w)
        (by rw [← wordResolution_cons]; exact wordResolution_mem (c :: w))]
    congr 1

/-- The canonical map takes diagrams with `d` chords to classes of elements of `I ^ d`. -/
theorem map_canonical_gradedPart_le (d : ℕ) :
    Submodule.map (canonical k n).toLinearMap (HorizontalAlgebra.gradedPart k n d) ≤
      LinearMap.range (cls k ↥((endpointPerm n).ker) d) := by
  rw [HorizontalAlgebra.gradedPart, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  obtain rfl : w.length = d := hw
  exact ⟨_, (canonical_ofWord w).symm⟩

/-- The class in degree one of a pure braid is the image of a combination of chords. -/
theorem gen_mem_map_canonical (g : ↥((endpointPerm n).ker)) :
    gen k ↥((endpointPerm n).ker) g ∈
      Submodule.map (canonical k n).toLinearMap (HorizontalAlgebra.gradedPart k n 1) := by
  have hA : ∀ s t : Fin n, tau k s t ∈
      Submodule.map (canonical k n).toLinearMap (HorizontalAlgebra.gradedPart k n 1) := by
    intro s t
    by_cases h : s = t
    · subst h
      have h0 : tau k s s = 0 := by
        have : (⟨Pure.A s s, Pure.A_mem s s⟩ : ↥((endpointPerm n).ker)) = 1 :=
          Subtype.ext (Pure.A_self s)
        rw [tau, this, gen_one]
      rw [h0]
      exact zero_mem _
    · refine ⟨HorizontalAlgebra.chord k s t h, Submodule.subset_span ⟨[Chord.mk s t h], rfl, ?_⟩,
        canonical_chord s t h⟩
      rw [HorizontalAlgebra.ofWord_singleton]
      rfl
  obtain ⟨g, hg⟩ := g
  have key : ∀ (g : GroupOn n) (hg : g ∈ (endpointPerm n).ker),
      gen k ↥((endpointPerm n).ker) ⟨g, hg⟩ ∈
        Submodule.map (canonical k n).toLinearMap (HorizontalAlgebra.gradedPart k n 1) := by
    intro g hg
    refine pure_induction (C := fun g => ∀ hg : g ∈ (endpointPerm n).ker,
      gen k ↥((endpointPerm n).ker) ⟨g, hg⟩ ∈
        Submodule.map (canonical k n).toLinearMap (HorizontalAlgebra.gradedPart k n 1))
      ?_ ?_ ?_ hg hg
    · intro hg
      have : (⟨1, hg⟩ : ↥((endpointPerm n).ker)) = 1 := rfl
      rw [this, gen_one]
      exact zero_mem _
    · intro s t g ih hg
      have hg' : g ∈ (endpointPerm n).ker := by
        have := mul_mem (inv_mem (Pure.A_mem s t)) hg
        rwa [inv_mul_cancel_left] at this
      have : (⟨Pure.A s t * g, hg⟩ : ↥((endpointPerm n).ker)) =
          ⟨Pure.A s t, Pure.A_mem s t⟩ * ⟨g, hg'⟩ := rfl
      rw [this, gen_mul]
      exact add_mem (hA s t) (ih hg')
    · intro s t g ih hg
      have hg' : g ∈ (endpointPerm n).ker := by
        have := mul_mem (Pure.A_mem s t) hg
        rwa [mul_inv_cancel_left] at this
      have : (⟨(Pure.A s t)⁻¹ * g, hg⟩ : ↥((endpointPerm n).ker)) =
          (⟨Pure.A s t, Pure.A_mem s t⟩ : ↥((endpointPerm n).ker))⁻¹ *
            ⟨g, hg'⟩ := rfl
      rw [this, gen_mul, gen_inv]
      exact add_mem (neg_mem (hA s t)) (ih hg')
  exact key g hg

/-- Products of `d` diagrams with one chord are combinations of diagrams with `d` chords. -/
theorem gradedPart_one_pow_le (d : ℕ) :
    HorizontalAlgebra.gradedPart k n 1 ^ d ≤ HorizontalAlgebra.gradedPart k n d := by
  induction d with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact SetLike.GradedOne.one_mem
  | succ d ih =>
    rw [pow_succ]
    exact Submodule.mul_le.2 fun x hx y hy => SetLike.mul_mem_graded (ih hx) hy

/-- The canonical map is onto in each degree: the classes of the elements of `I ^ d` are the
images of the combinations of diagrams with `d` chords. -/
theorem map_canonical_gradedPart (d : ℕ) :
    Submodule.map (canonical k n).toLinearMap (HorizontalAlgebra.gradedPart k n d) =
      LinearMap.range (cls k ↥((endpointPerm n).ker) d) := by
  refine le_antisymm (map_canonical_gradedPart_le d) ?_
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  have h1 : Submodule.span k (Set.range (gen k ↥((endpointPerm n).ker))) ≤
      Submodule.map (canonical k n).toLinearMap (HorizontalAlgebra.gradedPart k n 1) :=
    Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact gen_mem_map_canonical g)
  have h2 := pow_le_pow_left' h1 d
  rw [← Submodule.map_pow] at h2
  exact Submodule.map_mono (gradedPart_one_pow_le d) (h2 (cls_mem_span_pow d x hx))

end CatLib.ArtinBraid

/-!
## Leading terms of the Magnus expansion

The term of degree `d` of the Magnus expansion of pure braids vanishes on `I ^ (d + 1)`, so it
induces a map on the associated graded ring. This map is a left inverse of the canonical map:
for combed diagrams this follows from the recursion for the Magnus expansion by induction on
the number of strands, and the combed diagrams span. Hence the term of degree `d` of the
Magnus expansion of a product of `d` elements `A s t - 1` is the diagram with the
corresponding chords, and the Magnus expansion induces an isomorphism from
`I ^ d / I ^ (d + 1)` onto the space of diagrams with `d` chords.
-/

namespace CatLib.ArtinBraid

open GroupOn Combing CatLib.ChordDiagram CatLib.GroupAlgebra MonoidAlgebra GradedCompletion

variable (k : Type*) [CommRing k]

/-- The term of degree `d` of the Magnus expansion of pure braids on `n` strands, as a linear
map on the group algebra of the pure braid group. -/
noncomputable def leading (n d : ℕ) :
    MonoidAlgebra k ↥((endpointPerm n).ker) →ₗ[k] HorizontalAlgebra k n :=
  component (HorizontalAlgebra.gradedPart k n) d ∘ₗ magnusLin k n

variable {k}

/-- The term of degree `d` of the Magnus expansion is the component of degree `d` of its
linear extension to the group algebra. -/
theorem leading_apply (n d : ℕ) (x : MonoidAlgebra k ↥((endpointPerm n).ker)) :
    leading k n d x = component (HorizontalAlgebra.gradedPart k n) d (magnusLin k n x) :=
  rfl

/-- The term of degree `d` of the Magnus expansion vanishes on `I ^ (d + 1)`. -/
theorem leading_eq_zero {n d : ℕ} {x : MonoidAlgebra k ↥((endpointPerm n).ker)}
    (hx : x ∈ augPow k ↥((endpointPerm n).ker) (d + 1)) : leading k n d x = 0 :=
  mem_degreeGE.1 (magnusLin_mem_degreeGE k n hx) d (Nat.lt_succ_self d)

/-- The term of degree `d` of the Magnus expansion is a diagram with `d` chords. -/
theorem leading_mem (n d : ℕ) (x : MonoidAlgebra k ↥((endpointPerm n).ker)) :
    leading k n d x ∈ HorizontalAlgebra.gradedPart k n d :=
  component_mem d _

variable (k) in
/-- The map induced on the associated graded ring by the term of degree `d` of the Magnus
expansion. -/
noncomputable def grLeading (n d : ℕ) :
    Gr k ↥((endpointPerm n).ker) →ₗ[k] HorizontalAlgebra k n :=
  descend d (leading k n d) fun _ hx => leading_eq_zero hx

/-- On the class of an element of `I ^ d`, the induced map is the term of degree `d` of the
Magnus expansion of that element. -/
theorem grLeading_cls (n d : ℕ) (x : ↥(augPow k ↥((endpointPerm n).ker) d)) :
    grLeading k n d (cls k ↥((endpointPerm n).ker) d x) = leading k n d x :=
  descend_cls d _ _ x

/-- The term of degree `a + b` of the product of a homogeneous element of degree `a` and a
series. -/
theorem component_ofHomogeneous_mul {A : Type*} [Ring A] [Algebra k A] {𝒜 : ℕ → Submodule k A}
    [SetLike.GradedMonoid 𝒜] (a b : ℕ) (x : 𝒜 a) (Y : GradedCompletion 𝒜) :
    component 𝒜 (a + b) (ofHomogeneous 𝒜 a x * Y) = (x : A) * component 𝒜 b Y := by
  rw [component_mul, Finset.sum_eq_single (a, b)]
  · rw [component_ofHomogeneous_self]
  · intro p hp hne
    rw [component_ofHomogeneous, ite_eq_right, zero_mul]
    intro h
    have hp' : p.1 + p.2 = a + b := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact hne (Prod.ext h (by simp only at h ⊢; omega))
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2
      (rfl : (a, b).1 + (a, b).2 = a + b)) h

/-- The image of a homogeneous element under the map of completions induced by `strandFree`. -/
theorem strandFreeCompletion_ofHomogeneous {n : ℕ} (j : Fin n) (a : ℕ)
    (u : FreeAlgebra.gradedPart k (Fin j) a) :
    ∃ h, HorizontalAlgebra.strandFreeCompletion k j
        (ofHomogeneous (FreeAlgebra.gradedPart k (Fin j)) a u) =
      ofHomogeneous (HorizontalAlgebra.gradedPart k n) a
        ⟨HorizontalAlgebra.strandFree k j (u : FreeAlgebra k (Fin j)), h⟩ := by
  have h : HorizontalAlgebra.strandFree k j (u : FreeAlgebra k (Fin j)) ∈
      HorizontalAlgebra.gradedPart k n a := by
    have := component_mem a (HorizontalAlgebra.strandFreeCompletion k j
      (ofHomogeneous (FreeAlgebra.gradedPart k (Fin j)) a u))
    rwa [HorizontalAlgebra.strandFreeCompletion, component_map,
      component_ofHomogeneous_self] at this
  refine ⟨h, GradedCompletion.ext fun d => ?_⟩
  rw [HorizontalAlgebra.strandFreeCompletion, component_map, component_ofHomogeneous,
    component_ofHomogeneous]
  split_ifs
  · rfl
  · exact map_zero _

/-- The image of a homogeneous element under the map of completions induced by `strandFree` at
the last strand. -/
theorem strandFreeCompletion_last_ofHomogeneous (n a : ℕ)
    (u : FreeAlgebra.gradedPart k (Fin n) a) :
    ∃ h, HorizontalAlgebra.strandFreeCompletion k (Fin.last n)
        (ofHomogeneous (FreeAlgebra.gradedPart k (Fin n)) a u) =
      ofHomogeneous (HorizontalAlgebra.gradedPart k (n + 1)) a
        ⟨HorizontalAlgebra.strandFree k (Fin.last n) (u : FreeAlgebra k (Fin n)), h⟩ :=
  strandFreeCompletion_ofHomogeneous (Fin.last n) a u

/-- The resolution of the chord joining a strand to the last strand is the image of `x_i - 1`
under the inclusion of the group algebra of the free group. -/
theorem chordResolution_last {n : ℕ} (i : Fin n) :
    chordResolution k (Chord.mk i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne) =
      combFreeAlg k n (single (FreeGroup.of i) 1 - 1) := by
  rw [chordResolution_mk, map_sub, map_one, combFreeAlg_single]
  congr 2
  exact Subtype.ext (combing_symm_inl_of n i).symm

/-- The resolution of a word of chords on the last strand. -/
theorem wordResolution_lastChords {n : ℕ} (l : List (Fin n)) :
    wordResolution k (HorizontalAlgebra.lastChords n l) =
      combFreeAlg k n (l.map fun i => single (FreeGroup.of i) (1 : k) - 1).prod := by
  rw [wordResolution, HorizontalAlgebra.lastChords, List.map_map, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => chordResolution_last i

/-- The resolution of a chord away from the last strand is the image of the resolution of the
chord on one strand less. -/
theorem chordResolution_castSucc {n : ℕ} (c : Chord n) :
    chordResolution k c.castSucc = combInclAlg k n (chordResolution k c) := by
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
  rw [Chord.castSucc_mk, chordResolution_mk, chordResolution_mk, map_sub, map_one,
    combInclAlg_single]
  congr 2
  refine Subtype.ext ?_
  rw [combing_symm_inr]
  exact (inclSucc_A i j).symm

/-- Adding a straight last strand to the chords of a word adds a straight last strand to
its resolution. -/
theorem wordResolution_map_castSucc {n : ℕ} (w : List (Chord n)) :
    wordResolution k (w.map Chord.castSucc) = combInclAlg k n (wordResolution k w) := by
  rw [wordResolution, wordResolution, List.map_map, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun c _ => chordResolution_castSucc c

/-- The leading term of the Magnus expansion of the resolution of a combed word, if the leading
terms are known on one strand less. -/
theorem leading_combed {n : ℕ}
    (T : ∀ w : List (Chord n), leading k n w.length (wordResolution k w) =
      HorizontalAlgebra.ofWord k w)
    (l : List (Fin n)) (w : List (Chord n)) :
    leading k (n + 1) (l.length + w.length)
        (wordResolution k (HorizontalAlgebra.lastChords n l ++ w.map Chord.castSucc)) =
      HorizontalAlgebra.ofWord k (HorizontalAlgebra.lastChords n l ++ w.map Chord.castSucc) := by
  obtain ⟨h, e⟩ := strandFreeCompletion_last_ofHomogeneous (k := k) n l.length
    ⟨(l.map (FreeAlgebra.ι k)).prod, FreeGroup.prod_ι_mem_gradedPart k (Fin n) l⟩
  rw [wordResolution_append, wordResolution_lastChords, wordResolution_map_castSucc,
    leading_apply, magnusLin_combFreeAlg_mul_combInclAlg, FreeGroup.magnusAlg_prod_of_sub_one,
    e, component_ofHomogeneous_mul, HorizontalAlgebra.component_inclSuccCompletion,
    ← leading_apply, T w, HorizontalAlgebra.ofWord_lastChords_append]
  change HorizontalAlgebra.strandFree k (Fin.last n) (l.map (FreeAlgebra.ι k)).prod * _ = _
  rw [HorizontalAlgebra.strandFree_last_prod]

/-- If the leading terms of the resolutions of all words on `n` strands are known, then on
`n + 1` strands the map induced by the leading term is a left inverse of the canonical map. -/
theorem grLeading_canonical_succ {n : ℕ}
    (T : ∀ w : List (Chord n), leading k n w.length (wordResolution k w) =
      HorizontalAlgebra.ofWord k w)
    {d : ℕ} {D : HorizontalAlgebra k (n + 1)} (hD : D ∈ HorizontalAlgebra.gradedPart k (n + 1) d) :
    grLeading k (n + 1) d (canonical k (n + 1) D) = D := by
  refine HorizontalAlgebra.combed_word_induction
    (C := fun D => grLeading k (n + 1) d (canonical k (n + 1) D) = D) ?_ ?_ ?_ ?_ hD
  · rw [map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro r x hx
    rw [map_smul, map_smul, hx]
  · intro l w hd
    have hlen : (HorizontalAlgebra.lastChords n l ++ w.map Chord.castSucc).length = d := by
      rw [List.length_append, HorizontalAlgebra.length_lastChords, List.length_map, hd]
    subst hlen
    rw [canonical_ofWord, grLeading_cls]
    have h := leading_combed T l w
    rwa [show l.length + w.length =
      (HorizontalAlgebra.lastChords n l ++ w.map Chord.castSucc).length by
        rw [List.length_append, HorizontalAlgebra.length_lastChords, List.length_map]] at h

/-- If the map induced by the leading term is a left inverse of the canonical map, then the
leading term of the resolution of a word is the diagram of the word. -/
theorem leading_wordResolution_of {n : ℕ}
    (S : ∀ (d : ℕ) (D : HorizontalAlgebra k n), D ∈ HorizontalAlgebra.gradedPart k n d →
      grLeading k n d (canonical k n D) = D) (w : List (Chord n)) :
    leading k n w.length (wordResolution k w) = HorizontalAlgebra.ofWord k w := by
  have h := S w.length (HorizontalAlgebra.ofWord k w) (Submodule.subset_span ⟨w, rfl, rfl⟩)
  rwa [canonical_ofWord, grLeading_cls] at h

/-- **Leading terms of the Magnus expansion.** The term of degree `d` of the Magnus expansion
of the resolution of a word with `d` chords, that is, of the product of the elements
`A s t - 1` for the chords of the word, is the diagram of the word. -/
theorem leading_wordResolution (n : ℕ) (w : List (Chord n)) :
    leading k n w.length (wordResolution k w) = HorizontalAlgebra.ofWord k w := by
  induction n with
  | zero =>
    cases w with
    | nil =>
      have h1 : (1 : MonoidAlgebra k ↥((endpointPerm 0).ker)) = single 1 1 := rfl
      rw [wordResolution_nil, leading_apply, h1, magnusLin_single, one_smul, magnus_zero]
      exact component_zero_one
    | cons c w =>
      obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
      exact i.elim0
  | succ n ih =>
    exact leading_wordResolution_of (fun d D hD => grLeading_canonical_succ ih hD) w

/-- The map induced on the associated graded ring by the term of degree `d` of the Magnus
expansion is a left inverse of the canonical map on the diagrams with `d` chords. -/
theorem grLeading_canonical {n d : ℕ} {D : HorizontalAlgebra k n}
    (hD : D ∈ HorizontalAlgebra.gradedPart k n d) : grLeading k n d (canonical k n D) = D := by
  cases n with
  | zero =>
    induction hD using Submodule.span_induction with
    | mem D hD =>
      obtain ⟨w, hw, rfl⟩ := hD
      obtain rfl : w.length = d := hw
      rw [canonical_ofWord, grLeading_cls]
      exact leading_wordResolution 0 w
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul r x _ hx => rw [map_smul, map_smul, hx]
  | succ n => exact grLeading_canonical_succ (leading_wordResolution n) hD

/-- **Injectivity on the associated graded pieces.** An element of `I ^ d` whose Magnus
expansion has no term of degree `d` lies in `I ^ (d + 1)`. -/
theorem mem_augPow_succ_of_leading_eq_zero {n d : ℕ} {x : MonoidAlgebra k ↥((endpointPerm n).ker)}
    (hx : x ∈ augPow k ↥((endpointPerm n).ker) d) (h : leading k n d x = 0) :
    x ∈ augPow k ↥((endpointPerm n).ker) (d + 1) := by
  have h1 : cls k ↥((endpointPerm n).ker) d ⟨x, hx⟩ ∈
      Submodule.map (canonical k n).toLinearMap (HorizontalAlgebra.gradedPart k n d) := by
    rw [map_canonical_gradedPart]
    exact ⟨_, rfl⟩
  obtain ⟨D, hD, e⟩ := h1
  have h2 := grLeading_canonical (k := k) hD
  have e' : canonical k n D = cls k ↥((endpointPerm n).ker) d ⟨x, hx⟩ := e
  rw [e', grLeading_cls, h] at h2
  rw [← cls_eq_zero_iff ⟨x, hx⟩, ← e', ← h2, map_zero]

/-- **Surjectivity on the associated graded pieces.** Every combination of diagrams with `d`
chords is the term of degree `d` of the Magnus expansion of an element of `I ^ d`. -/
theorem exists_leading_eq {n d : ℕ} {D : HorizontalAlgebra k n}
    (hD : D ∈ HorizontalAlgebra.gradedPart k n d) :
    ∃ x ∈ augPow k ↥((endpointPerm n).ker) d, leading k n d x = D := by
  obtain ⟨⟨x, hx⟩, e⟩ := map_canonical_gradedPart_le (k := k) d (Submodule.mem_map_of_mem hD)
  refine ⟨x, hx, ?_⟩
  have h2 := grLeading_canonical (k := k) hD
  have e' : cls k ↥((endpointPerm n).ker) d ⟨x, hx⟩ = canonical k n D := e
  rwa [← e', grLeading_cls] at h2

end CatLib.ArtinBraid
