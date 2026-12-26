/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.SemisimpleAbelian.Fusion.
-/
module
/-
Recognition of semisimple, locally finite, finite, multifusion and fusion categories from
a Schur class of objects whose finite direct sums exhaust the category.
-/
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.TensorCategory.LocallyFinite.Properties

@[expose] public section
open CatLib
/-! # Recognising semisimple and fusion categories -/

universe w v u

/-! ## Finite length and semisimplicity from direct sum decompositions -/

/-! ## Recognising fusion categories -/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib.TensorCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Class

variable (P : C → Prop)

variable [MonoidalCategory C]

end Class

section Family

variable {I : Type*} (S : I → C)

omit [Linear k C] in
/-- A family of objects in which every morphism between members is zero or an
isomorphism, and whose finite biproducts exhaust the category, makes it semisimple. -/
theorem isSemisimple_of_family
    (hschur : ∀ i j (f : S i ⟶ S j), f = 0 ∨ IsIso f)
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) : HasSimpleBiproducts C :=
  isSemisimple_of_schur C (· ∈ Set.range S) (schur_range_of_family S hschur)
    (forall_bicone_range_of_family S hdec)

/-- A linear category with finite biproducts is locally finite when its objects are the
finite biproducts of the members of a family in which every morphism between members is
zero or an isomorphism and the spaces `S i ⟶ S j` are finite dimensional. -/
theorem isLocallyFinite_of_family [HasFiniteBiproducts C]
    (hschur : ∀ i j (f : S i ⟶ S j), f = 0 ∨ IsIso f)
    (hfin : ∀ i j, Module.Finite k (S i ⟶ S j))
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) : AdmitsLocallyFinite k C := by
  refine isLocallyFinite_of_schur k (· ∈ Set.range S) (schur_range_of_family S hschur) ?_
    (forall_bicone_range_of_family S hdec)
  rintro X Y ⟨i, rfl⟩ ⟨j, rfl⟩
  exact hfin i j

variable [MonoidalCategory C]

end Family

section Split

variable {I : Type*} (S : I → C)

variable [MonoidalCategory C]

end Split

end SemisimpleAbelian
