/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Semisimple.SchurFamily
public import Canon.Lemmas.Semisimple.SchurMultiplicity
public import Canon.Lemmas.TensorCat.SemisimpleDirectSum
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section
/-! # Semisimplicity of the image of a full functor -/

/-! ## Decompositions from resolutions of the identity -/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C}

/-- A finite orthonormal system of morphisms `a t : X (idx t) ⟶ Z`, `b t : Z ⟶ X (idx t)` whose
idempotents `b t ≫ a t` sum to the identity of `Z` is a decomposition of `Z`. -/
theorem Decomposition.nonempty_of_orthonormal {Z : C} {T : Type*} [Fintype T] (idx : T → I)
    (a : ∀ t, X (idx t) ⟶ Z) (b : ∀ t, Z ⟶ X (idx t)) (hab : ∀ t, a t ≫ b t = 𝟙 (X (idx t)))
    (hab' : ∀ t t', t ≠ t' → a t ≫ b t' = 0) (hsum : ∑ t, b t ≫ a t = 𝟙 Z) :
    Nonempty (Decomposition X Z) := by
  let ε : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨{
    n := Fintype.card T
    idx := fun j => idx (ε.symm j)
    ι := fun j => a (ε.symm j)
    π := fun j => b (ε.symm j)
    ι_π := fun j => hab _
    ι_π_ne := fun j j' h => hab' _ _ fun h' => h (ε.symm.injective h')
    total := ?_ }⟩
  rw [← hsum]
  exact Equiv.sum_comp ε.symm fun t => b t ≫ a t

/-- Let `q` be an idempotent endomorphism of `Z` that is a sum `∑ t ∈ s, p t ≫ i t` of
morphisms through members of a Hom-orthogonal family with scalar endomorphisms. Then `q` is the
sum `∑ t, b t ≫ a t` of a finite orthonormal system `a t : X (idx' t) ⟶ Z`,
`b t : Z ⟶ X (idx' t)`. -/
theorem exists_orthonormal_of_sum_comp_of_finset (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {Z : C} {T : Type*} (idx : T → I)
    (s : Finset T) :
    ∀ (q : Z ⟶ Z) (p : ∀ t, Z ⟶ X (idx t)) (i : ∀ t, X (idx t) ⟶ Z), q ≫ q = q →
      ∑ t ∈ s, p t ≫ i t = q →
      ∃ (T' : Type) (_ : Fintype T') (idx' : T' → I) (a : ∀ t, X (idx' t) ⟶ Z)
        (b : ∀ t, Z ⟶ X (idx' t)),
        (∀ t, a t ≫ b t = 𝟙 (X (idx' t))) ∧ (∀ t t', t ≠ t' → a t ≫ b t' = 0) ∧
          ∑ t, b t ≫ a t = q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro q p i _ hq
    refine ⟨Empty, inferInstance, Empty.elim, fun t => t.elim, fun t => t.elim,
      fun t => t.elim, fun t => t.elim, ?_⟩
    rw [← hq]
    simp
  | insert t₀ s ht₀ ih =>
    intro q p i hqq hq
    -- the sum over `s` alone
    have hs' : ∑ t ∈ s, p t ≫ i t = q - p t₀ ≫ i t₀ := by
      rw [Finset.sum_insert ht₀] at hq
      rw [← hq]; abel
    by_cases hι : i t₀ ≫ q = 0
    · -- the summand `t₀` does not contribute
      refine ih q (fun t => q ≫ p t) (fun t => i t ≫ q) hqq ?_
      have : ∑ t ∈ s, (q ≫ p t) ≫ i t ≫ q = q ≫ (∑ t ∈ s, p t ≫ i t) ≫ q := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun t _ => by simp only [Category.assoc]
      rw [this, hs', Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, hι, comp_zero,
        comp_zero, sub_zero, hqq, hqq]
    · -- split off a copy of `X (idx t₀)`
      have hιq : (i t₀ ≫ q) ≫ q = i t₀ ≫ q := by rw [Category.assoc, hqq]
      have hex : ∃ t₁, (i t₀ ≫ q) ≫ p t₁ ≠ 0 := by
        by_contra hcon
        apply hι
        have h0 : ∀ t, (i t₀ ≫ q) ≫ p t = 0 := fun t => not_not.mp (not_exists.mp hcon t)
        have h1 : i t₀ ≫ q = (i t₀ ≫ q) ≫ ∑ t ∈ insert t₀ s, p t ≫ i t := by rw [hq, hιq]
        rw [h1, Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [← Category.assoc, h0, zero_comp]
      obtain ⟨t₁, ht₁⟩ := hex
      have hidx : idx t₀ = idx t₁ := by
        by_contra hne
        exact ht₁ (o.eq_zero hne _)
      obtain ⟨c, hc⟩ := hs (idx t₀) ((i t₀ ≫ q) ≫ p t₁ ≫ eqToHom (congrArg X hidx.symm))
      have hc0 : c ≠ 0 := by
        rintro rfl
        apply ht₁
        rw [zero_smul] at hc
        have : (i t₀ ≫ q) ≫ p t₁ =
            ((i t₀ ≫ q) ≫ p t₁ ≫ eqToHom (congrArg X hidx.symm)) ≫
              eqToHom (congrArg X hidx) := by
          simp
        rw [this, hc, zero_comp]
      generalize p t₁ ≫ eqToHom (congrArg X hidx.symm) = w at hc
      have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0
      -- the new pair
      have hab₀ : (i t₀ ≫ q) ≫ (c⁻¹ • (q ≫ w)) = 𝟙 (X (idx t₀)) := by
        rw [Linear.comp_smul, ← Category.assoc, hιq, hc, smul_smul, hcc, one_smul]
      have hqb : q ≫ (c⁻¹ • (q ≫ w)) = c⁻¹ • (q ≫ w) := by
        rw [Linear.comp_smul, ← Category.assoc, hqq]
      generalize hι' : i t₀ ≫ q = a₀ at hab₀ hιq
      generalize c⁻¹ • (q ≫ w) = b₀ at hab₀ hqb
      have hq'q' : (q - b₀ ≫ a₀) ≫ (q - b₀ ≫ a₀) = q - b₀ ≫ a₀ := by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, hqq,
          Category.assoc b₀ a₀ q, hιq, ← Category.assoc q b₀ a₀, hqb,
          Category.assoc b₀ a₀ (b₀ ≫ a₀), ← Category.assoc a₀ b₀ a₀, hab₀, Category.id_comp]
        abel
      have ha₀q' : a₀ ≫ (q - b₀ ≫ a₀) = 0 := by
        rw [Preadditive.comp_sub, hιq, ← Category.assoc, hab₀, Category.id_comp, sub_self]
      have hq'b₀ : (q - b₀ ≫ a₀) ≫ b₀ = 0 := by
        rw [Preadditive.sub_comp, hqb, Category.assoc, hab₀, Category.comp_id, sub_self]
      have hqq' : q ≫ (q - b₀ ≫ a₀) = q - b₀ ≫ a₀ := by
        rw [Preadditive.comp_sub, hqq, ← Category.assoc, hqb]
      have hq'q : (q - b₀ ≫ a₀) ≫ q = q - b₀ ≫ a₀ := by
        rw [Preadditive.sub_comp, hqq, Category.assoc, hιq]
      have hi₀q' : i t₀ ≫ (q - b₀ ≫ a₀) = 0 := by
        rw [← hqq', ← Category.assoc, hι', ha₀q']
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = q - b₀ ≫ a₀ := ⟨_, rfl⟩
      rw [← hQ] at hq'q' ha₀q' hq'b₀ hqq' hq'q hi₀q'
      have hsumQ : ∑ t ∈ s, (Q ≫ p t) ≫ i t ≫ Q = Q := by
        have h1 : ∑ t ∈ s, (Q ≫ p t) ≫ i t ≫ Q = Q ≫ (∑ t ∈ s, p t ≫ i t) ≫ Q := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun t _ => by simp only [Category.assoc]
        rw [h1, hs', Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, hi₀q',
          comp_zero, comp_zero, sub_zero, hqq', hq'q']
      obtain ⟨T', hT', idx', a, b, hab, hab', hsum⟩ :=
        ih Q (fun t => Q ≫ p t) (fun t => i t ≫ Q) hq'q' hsumQ
      have hae : ∀ t, a t ≫ Q = a t := fun t => by
        rw [← hsum]; exact comp_sum_of_orthonormal idx' a b hab hab' t
      have heb : ∀ t, Q ≫ b t = b t := fun t => by
        rw [← hsum]; exact sum_comp_of_orthonormal idx' a b hab hab' t
      refine ⟨Option T', inferInstance, fun x => x.elim (idx t₀) idx',
        fun x => match x with
          | none => a₀
          | some t => a t,
        fun x => match x with
          | none => b₀
          | some t => b t, ?_, ?_, ?_⟩
      · rintro (_ | t)
        · exact hab₀
        · exact hab t
      · rintro (_ | t) (_ | t') h
        · exact absurd rfl h
        · change a₀ ≫ b t' = 0
          rw [← heb t', ← Category.assoc, ha₀q', zero_comp]
        · change a t ≫ b₀ = 0
          rw [← hae t, Category.assoc, hq'b₀, comp_zero]
        · exact hab' t t' fun h' => h (congrArg some h')
      · rw [Fintype.sum_option]
        change b₀ ≫ a₀ + ∑ t, b t ≫ a t = q
        rw [hsum, hQ]; abel

/-- **Resolutions give decompositions.** If the identity of `Z` is a finite sum
`∑ t, p t ≫ i t` with `p t : Z ⟶ X (idx t)` and `i t : X (idx t) ⟶ Z`, where `X` is a
Hom-orthogonal family of objects with scalar endomorphisms, then `Z` is a finite direct sum of
members of `X`. -/
theorem Decomposition.nonempty_of_sum_comp_eq_id (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {Z : C} {T : Type*} [Fintype T]
    (idx : T → I) (p : ∀ t, Z ⟶ X (idx t)) (i : ∀ t, X (idx t) ⟶ Z)
    (h : ∑ t, p t ≫ i t = 𝟙 Z) : Nonempty (Decomposition X Z) := by
  obtain ⟨T', hT', idx', a, b, hab, hab', hsum⟩ :=
    exists_orthonormal_of_sum_comp_of_finset o hs idx Finset.univ (𝟙 Z) p i
      (Category.id_comp _) h
  exact Decomposition.nonempty_of_orthonormal idx' a b hab hab' hsum

end CategoryTheory.Semisimple

/-! ## The endomorphism ring of a finite direct sum of objects with scalar endomorphisms -/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
variable {I : Type w} {S : I → D}

/-- **Semisimplicity from a Schur family.** Let `S` be a Hom-orthogonal family of nonzero
objects with scalar endomorphisms in a category that is linear over a field, such that every
object is a finite direct sum of members of the family. Then the category is semisimple, the
members of the family are simple and pairwise not isomorphic, and every simple object is
isomorphic to a member of the family. -/
theorem isSemisimple_of_forall_decomposition (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i)) (h0 : ∀ i, 𝟙 (S i) ≠ 0)
    (hdec : ∀ Y : D, Nonempty (Decomposition S Y)) :
    TensorCat.IsSemisimple D ∧ (∀ i, Simple (S i)) ∧
      (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      ∀ Y : D, Simple Y → ∃ i, Nonempty (Y ≅ S i) := by
  have hsimple : ∀ i, Simple (S i) := fun i => simple_of_forall_decomposition o hs hdec i (h0 i)
  refine ⟨⟨fun Y => ?_⟩, hsimple, fun i j ⟨e⟩ => ?_, fun Y hY => ?_⟩
  · obtain ⟨E⟩ := hdec Y
    obtain ⟨b, hb, hbil⟩ := E.exists_bicone
    exact TensorCat.IsSemisimpleObject.of_bicone
      ⟨E.n, fun j => S (E.idx j), b, fun j => hsimple _, hbil, ⟨eqToIso hb.symm⟩⟩
  · by_contra hij
    exact (isEmpty_iso_of_homOrthogonal o hij (h0 i)).false e
  · obtain ⟨E⟩ := hdec Y
    obtain ⟨i, ⟨e⟩⟩ := exists_iso_of_simple E
    exact ⟨i, ⟨e.symm⟩⟩

end CategoryTheory.Semisimple
