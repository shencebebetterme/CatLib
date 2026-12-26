/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.Semisimple.SchurMultiplicity.
-/
module
public import Canon.Lemmas.Semisimple.SchurMultiplicity

@[expose] public section
/-! # Multiplicities in finite direct sums of objects with scalar endomorphisms -/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C}

/-- The scalar by which an endomorphism of a member of a family with scalar endomorphisms
acts. -/
noncomputable def scalar (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (i : I)
    (f : X i ⟶ X i) : k :=
  Classical.choose (hs i f)

/-- An endomorphism of `X i` is its scalar times the identity. -/
theorem scalar_smul_id (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (i : I)
    (f : X i ⟶ X i) : scalar hs i f • 𝟙 (X i) = f :=
  (Classical.choose_spec (hs i f)).symm

/-- The scalar of `c • 𝟙` is `c`, when the identity of `X i` is not zero. -/
theorem scalar_eq (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) {f : X i ⟶ X i} {c : k} (h : f = c • 𝟙 (X i)) : scalar hs i f = c := by
  have h1 : (scalar hs i f - c) • 𝟙 (X i) = 0 := by
    rw [sub_smul, scalar_smul_id, ← h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hX)

/-- The scalar of the zero endomorphism is `0`. -/
theorem scalar_zero (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) : scalar hs i (0 : X i ⟶ X i) = 0 :=
  scalar_eq hs hX (zero_smul _ _).symm

/-- The scalar is additive. -/
theorem scalar_add (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) (f g : X i ⟶ X i) :
    scalar hs i (f + g) = scalar hs i f + scalar hs i g :=
  scalar_eq hs hX (by rw [add_smul, scalar_smul_id, scalar_smul_id])

/-- The scalar is homogeneous. -/
theorem scalar_smul (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) (c : k) (f : X i ⟶ X i) :
    scalar hs i (c • f) = c * scalar hs i f :=
  scalar_eq hs hX (by rw [mul_smul, scalar_smul_id])

namespace Decomposition

variable {Z : C}

/-- A morphism from a member `X i` of a Hom-orthogonal family to a decomposed object is the sum
of its components along the summands of type `i`. -/
theorem sum_comp_proj_comp_incl [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (i : I) (g : X i ⟶ Z) :
    ∑ t : {j : Fin D.n // D.idx j = i}, (g ≫ D.proj i t) ≫ D.incl i t = g := by
  have h1 : ∀ t : {j : Fin D.n // D.idx j = i},
      (g ≫ D.proj i t) ≫ D.incl i t = (g ≫ D.π t.1) ≫ D.ι t.1 := by
    intro t
    rw [Category.assoc, D.proj_incl, Category.assoc]
  rw [Finset.sum_congr rfl fun t _ => h1 t]
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => D.idx j = i) (p := fun j => D.idx j = i)
    (by simp) fun j => (g ≫ D.π j) ≫ D.ι j]
  rw [Finset.sum_filter]
  conv_rhs => rw [← D.comp_total g]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · rw [o.eq_zero (Ne.symm h) (g ≫ D.π j), Limits.zero_comp]

end Decomposition

namespace Decomposition

variable {Z : C}

/-- **Multiplicity-free decompositions as bicones.** If `Z` is a finite direct sum of members of
a Hom-orthogonal family `X` with scalar endomorphisms and the dimension of `X i ⟶ Z` is `1` for
the indices `i` with `P i` and `0` for the others, then `Z` is the vertex of a bilimit bicone
over the members `X i` with `P i`, each taken once. -/
theorem exists_bicone_of_finrank [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (hX : ∀ i, 𝟙 (X i) ≠ 0)
    (P : I → Prop) [DecidablePred P] [Fintype {i // P i}]
    (h : ∀ i, Module.finrank k (X i ⟶ Z) = if P i then 1 else 0) :
    ∃ b : Bicone (fun c : {i // P i} => X c.1), b.pt = Z ∧ Nonempty b.IsBilimit := by
  have hcard : ∀ c : {i // P i}, Fintype.card {j : Fin D.n // D.idx j = c.1} = 1 := fun c => by
    rw [← D.finrank_hom o hs hX c.1, h, ite_eq_left c.2]
  choose t ht using fun c => Fintype.card_eq_one_iff.mp (hcard c)
  have hbij : Function.Bijective fun c : {i // P i} => (t c).1 := by
    constructor
    · intro c c' hcc'
      apply Subtype.ext
      have h1 : (t c).1 = (t c').1 := hcc'
      rw [← (t c).2, ← (t c').2, h1]
    · intro j
      have hP : P (D.idx j) := by
        by_contra hP
        have h0 : Fintype.card {j' : Fin D.n // D.idx j' = D.idx j} = 0 := by
          rw [← D.finrank_hom o hs hX (D.idx j), h, ite_eq_right hP]
        exact (Fintype.card_eq_zero_iff.mp h0).false ⟨j, rfl⟩
      exact ⟨⟨D.idx j, hP⟩, congrArg Subtype.val (ht ⟨D.idx j, hP⟩ ⟨j, rfl⟩).symm⟩
  refine ⟨⟨Z, fun c => D.proj c.1 (t c), fun c => D.incl c.1 (t c), fun c c' => ?_⟩, rfl,
    ⟨isBilimitOfTotal _ ?_⟩⟩
  · by_cases hcc' : c = c'
    · subst hcc'
      rw [dite_eq_left rfl, D.incl_proj, ite_eq_left rfl]
      rfl
    · rw [dite_eq_right hcc']
      exact o.eq_zero (fun h' => hcc' (Subtype.ext h')) _
  · change ∑ c : {i // P i}, D.proj c.1 (t c) ≫ D.incl c.1 (t c) = 𝟙 Z
    rw [← D.total]
    exact Fintype.sum_bijective _ hbij _ _ fun c => D.proj_incl c.1 (t c)

end Decomposition

end CategoryTheory.Semisimple
