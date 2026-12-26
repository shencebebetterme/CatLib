/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.SemisimpleAbelian.Fusion.
-/
module
/-
Recognition of semisimple, locally finite, finite, multifusion and fusion categories from
a Schur class of objects whose finite direct sums exhaust the category.
-/
public import Canon.Lemmas.SemisimpleAbelian.Fusion
public import Canon.Lemmas.TensorCat.LocallyFinite.Additional

@[expose] public section
/-! # Recognising semisimple and fusion categories -/

universe w v u

/-! ## Finite length and semisimplicity from direct sum decompositions -/

/-! ## Recognising fusion categories -/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Class

variable (P : C → Prop)

variable [MonoidalCategory C]

/-- Recognition of fusion categories: a multifusion category as in
`isMultifusion_of_schur` in which the endomorphisms of the unit object are the scalars. -/
theorem isFusion_of_schur [HasFiniteBiproducts C]
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hfin : ∀ S T : C, P S → P T → Module.Finite k (S ⟶ T))
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    {m : ℕ} (R : Fin m → C) (hR : ∀ A : C, P A → IsZero A ∨ ∃ j, Nonempty (A ≅ R j))
    (hrigid : Nonempty (RigidCategory C)) (hadd : MonoidalPreadditive C)
    (hlin : MonoidalLinear k C)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) : IsFusion k C := by
  have h := isMultifusion_of_schur k P schur hfin hdec R hR hrigid hadd hlin
  exact { toIsMultifusion := h, unit_end := hunit }

end Class

section Family

variable {I : Type*} (S : I → C)

omit [Linear k C] in
/-- A family of objects in which every morphism between members is zero or an
isomorphism, and whose finite biproducts exhaust the category, makes it semisimple. -/
theorem isSemisimple_of_family
    (hschur : ∀ i j (f : S i ⟶ S j), f = 0 ∨ IsIso f)
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) : IsSemisimple C :=
  isSemisimple_of_schur C (· ∈ Set.range S) (schur_range_of_family S hschur)
    (forall_bicone_range_of_family S hdec)

/-- A linear category with finite biproducts is locally finite when its objects are the
finite biproducts of the members of a family in which every morphism between members is
zero or an isomorphism and the spaces `S i ⟶ S j` are finite dimensional. -/
theorem isLocallyFinite_of_family [HasFiniteBiproducts C]
    (hschur : ∀ i j (f : S i ⟶ S j), f = 0 ∨ IsIso f)
    (hfin : ∀ i j, Module.Finite k (S i ⟶ S j))
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) : IsLocallyFinite k C := by
  refine isLocallyFinite_of_schur k (· ∈ Set.range S) (schur_range_of_family S hschur) ?_
    (forall_bicone_range_of_family S hdec)
  rintro X Y ⟨i, rfl⟩ ⟨j, rfl⟩
  exact hfin i j

variable [MonoidalCategory C]

end Family

section Split

variable {I : Type*} (S : I → C)

variable [MonoidalCategory C]

/-- Recognition of multifusion categories from a finite family of split simple objects:
the endomorphisms of the members of `S` are scalars, there are no non-zero morphisms
between different members, and every object is a finite biproduct of members. -/
theorem isMultifusion_of_split_family [HasFiniteBiproducts C] [Finite I]
    (hend : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0)
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (hrigid : Nonempty (RigidCategory C)) (hadd : MonoidalPreadditive C)
    (hlin : MonoidalLinear k C) : IsMultifusion k C :=
  isMultifusion_of_family k S (eq_zero_or_isIso_of_split k S hend horth)
    (finite_hom_of_split k S hend horth) hdec hrigid hadd hlin

end Split

end SemisimpleAbelian
