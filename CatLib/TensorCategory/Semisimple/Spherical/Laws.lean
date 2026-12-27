/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.PivotalDim.Properties
public import CatLib.TensorCategory.SimpleClass.Properties
public import CatLib.TensorCategory.SplittingFamily.Properties
public import CatLib.TensorCategory.Semisimple.Spherical.Properties
public import CatLib.TensorCategory.GlobalDimSpherical.Properties

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Simple objects and splitting families of a semisimple spherical category -/

universe w v u

namespace CategoryTheory

open scoped TensorProduct

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

namespace IsSimpleObject

/-- The identity of a simple object is not zero. -/
theorem id_ne_zero {X : C} (h : IsSimpleObject k X) : 𝟙 X ≠ 0 :=
  CatLib.id_ne_zero_of_bijective_algebraMap h

/-- Every endomorphism of a simple object is a scalar multiple of the identity. -/
theorem exists_smul_id_eq {X : C} (h : IsSimpleObject k X) (f : X ⟶ X) :
    ∃ a : k, a • 𝟙 X = f :=
  CatLib.exists_smul_id_eq h f

end IsSimpleObject

/-- An object is simple exactly when its endomorphisms form a space of dimension one. -/
theorem isSimpleObject_iff_finrank (X : C) :
    IsSimpleObject k X ↔ Module.finrank k (X ⟶ X) = 1 :=
  bijective_algebraMap_end_iff_finrank X

variable {J : Type*} {S : J → C}

namespace IsSplittingFamily

variable (h : IsSplittingFamily k S)

include h

/-- The identity of a member of a splitting family is not zero. -/
theorem id_ne_zero (j : J) : 𝟙 (S j) ≠ 0 := by
  intro h0
  obtain ⟨a, b, hab⟩ := (h.1 j).exists_pair_ne
  apply hab
  apply End.ext
  rw [← Category.comp_id a.asHom, ← Category.comp_id b.asHom, h0, Limits.comp_zero, Limits.comp_zero]

/-- The members of a splitting family are simple (Barrett–Westbury, Lemma 2.11). -/
theorem isSimpleObject (j : J) : IsSimpleObject k (S j) :=
  Splitting.bijective_algebraMap_end h.id_ne_zero h.2.2 j

/-- Every endomorphism of a member of a splitting family is a scalar multiple of the
identity. -/
theorem exists_smul_id_eq (j : J) (g : S j ⟶ S j) : ∃ a : k, a • 𝟙 (S j) = g :=
  Splitting.exists_smul_id_eq h.id_ne_zero h.2.2 j g

/-- There is no non-zero morphism between distinct members of a splitting family. -/
theorem eq_zero_of_ne {i j : J} (hij : i ≠ j) (g : S i ⟶ S j) : g = 0 :=
  Splitting.eq_zero_of_ne h.id_ne_zero h.2.2 hij g

/-- The identity of every object is a finite sum of composites through members of a splitting
family. -/
theorem exists_sum_comp_eq_id (X : C) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)), ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X :=
  Splitting.exists_sum_comp_eq_id h.2.2 X

/-- Every simple object is isomorphic to a member of a splitting family (Barrett–Westbury,
Lemma 2.11). -/
theorem exists_iso {X : C} (hX : IsSimpleObject k X) : ∃ j, Nonempty (X ≅ S j) :=
  Splitting.exists_iso h.isSimpleObject h.exists_sum_comp_eq_id hX

/-- Any complete system of pairwise non-isomorphic simple objects is a splitting family, if
there is a splitting family at all. -/
theorem of_complete {J' : Type*} {S' : J' → C} (hs : ∀ j, IsSimpleObject k (S' j))
    (hinj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hc : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S' j)) :
    IsSplittingFamily k S' :=
  ⟨fun j => ⟨⟨1, 0, fun e => (hs j).id_ne_zero (congrArg End.asHom e)⟩⟩, hinj,
    Splitting.bijective_of_complete h.id_ne_zero h.2.2 hs hinj hc⟩

end IsSplittingFamily

/-- The splitting condition in elementary terms: the members are simple, there is no non-zero
morphism between distinct members, and every identity is a finite sum of composites through
members. -/
theorem isSplittingFamily_iff :
    IsSplittingFamily k S ↔ (∀ j, IsSimpleObject k (S j)) ∧
      (∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0) ∧
      ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
        ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X := by
  refine ⟨fun h => ⟨h.isSimpleObject, fun _ _ hij g => h.eq_zero_of_ne hij g,
    h.exists_sum_comp_eq_id⟩, fun h => ⟨fun j => ⟨⟨1, 0, fun e => (h.1 j).id_ne_zero (congrArg End.asHom e)⟩⟩,
    fun i j ⟨e⟩ => ?_, Splitting.bijective_of_orthogonal h.1 h.2.1 h.2.2⟩⟩
  by_contra hij
  apply (h.1 i).id_ne_zero
  rw [← e.hom_inv_id, h.2.1 i j hij e.hom, Limits.zero_comp]

/-- Two complete systems of pairwise non-isomorphic simple objects are in bijection, with
corresponding members isomorphic. -/
theorem exists_equiv_of_complete {J' : Type*} {S' : J' → C} (hS : ∀ j, IsSimpleObject k (S j))
    (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j))
    (hS' : ∀ j, IsSimpleObject k (S' j)) (hS'inj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hS'all : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S' j)) :
    ∃ e : J ≃ J', ∀ j, Nonempty (S j ≅ S' (e j)) :=
  exists_equiv_of_forall_exists_iso hS hSinj hSall hS' hS'inj hS'all

section Spherical

open MonoidalCategory

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalStructure C]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

variable (k C) in
/-- The dimension of an additive spherical category is the sum of the squares of the dimensions of
the simple objects, one of each isomorphism class. -/
theorem IsAdditiveSpherical.categoryDim_eq_finsum_mem [hC : IsAdditiveSpherical k C] :
    IsAdditiveSpherical.categoryDim k C =
      ∑ᶠ c ∈ Quotient.mk (isIsomorphicSetoid C) '' {X : C | IsSimpleObject k X},
        ChosenPivotal.scalarRightDim k (Quotient.out c) ^ 2 := by
  have hd : ∀ X : C, (RingEquiv.ofBijective (algebraMap k (End (𝟙_ C)))
      hC.algebraMap_bijective).symm (End.of (ChosenPivotal.rightDim X)) = ChosenPivotal.scalarRightDim k X :=
    fun X => ringEquiv_ofBijective_symm_apply _ _
  simp only [← hd]
  unfold IsAdditiveSpherical.categoryDim IsAdditiveSpherical.extendedDim
  dsimp only
  split_ifs with h
  · exact (finsum_mem_eq_sum _ h).symm
  · exact (finsum_mem_eq_zero_of_infinite h).symm

/-- The dimension of an additive spherical category is the sum of the squares of the dimensions
of the members of any complete system of pairwise non-isomorphic simple objects: it does not
depend on the object chosen in each isomorphism class (Barrett–Westbury, Definition 2.13). -/
theorem IsAdditiveSpherical.categoryDim_eq_finsum [hC : IsAdditiveSpherical k C]
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsAdditiveSpherical.categoryDim k C = ∑ᶠ j, ChosenPivotal.scalarRightDim k (S j) ^ 2 :=
  (IsAdditiveSpherical.categoryDim_eq_finsum_mem k C).trans
    (finsum_mem_image_quotient_out (P := IsSimpleObject k) hS hSinj hSall
      (fun X => ChosenPivotal.scalarRightDim k X ^ 2)
      fun X Y ⟨e⟩ => by rw [ChosenPivotal.scalarRightDim_eq_of_iso k e])

/-- The dimension of an additive spherical category is the sum of the squares of the dimensions
of the members of a set of simple objects that contains exactly one isomorphic copy of every
simple object. -/
theorem IsAdditiveSpherical.categoryDim_eq_of_existsUnique [IsAdditiveSpherical k C]
    (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X → ∃! a, a ∈ J ∧ Nonempty (X ≅ (a : C))) :
    IsAdditiveSpherical.categoryDim k C =
      ∑ᶠ a : J, ChosenPivotal.scalarRightDim k ((a : {X : C // IsSimpleObject k X}) : C) ^ 2 :=
  IsAdditiveSpherical.categoryDim_eq_finsum
    (S := fun a : J => ((a : {X : C // IsSimpleObject k X}) : C)) (fun a => a.1.2)
    (fun a b h => by
      obtain ⟨c, -, hc⟩ := hJ a.1.1 a.1.2
      exact Subtype.ext ((hc a.1 ⟨a.2, ⟨Iso.refl _⟩⟩).trans (hc b.1 ⟨b.2, h⟩).symm))
    (fun X hX => by
      obtain ⟨c, ⟨hc, hiso⟩, -⟩ := hJ X hX
      exact ⟨⟨c, hc⟩, hiso⟩)

/-- The dimension of an additive spherical category, computed from a complete system of pairwise
non-isomorphic simple objects. -/
theorem IsAdditiveSpherical.categoryDim_eq_of_complete [IsAdditiveSpherical k C]
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsAdditiveSpherical.categoryDim k C = ChosenPivotal.categoryDim k S :=
  IsAdditiveSpherical.categoryDim_eq_finsum hS hSinj hSall

/-- In a semisimple spherical category every complete system of pairwise non-isomorphic simple
objects is a splitting family. -/
theorem IsSemisimpleSpherical.isSplittingFamily (hC : IsSemisimpleSpherical k C)
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsSplittingFamily k S := by
  obtain ⟨J₀, hJ₀⟩ := hC.2.2
  exact hJ₀.of_complete hS hSinj hSall

/-- In a finite semisimple spherical category a system of pairwise non-isomorphic simple objects
is finite. -/
theorem IsFiniteSemisimpleSpherical.finite (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j) :
    Finite J := by
  have hfin := hC.2
  have : Finite (Quotient.mk (isIsomorphicSetoid C) '' {X : C | IsSimpleObject k X}) := hfin
  refine Finite.of_injective
    (fun j => (⟨Quotient.mk (isIsomorphicSetoid C) (S j), S j, hS j, rfl⟩ :
      Quotient.mk (isIsomorphicSetoid C) '' {X : C | IsSimpleObject k X})) fun i j hij => ?_
  exact hSinj i j (Quotient.exact (Subtype.ext_iff.mp hij))

end Spherical

section Fusion

open CatLib.TensorCategory MonoidalCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]

/-- In a locally finite semisimple linear category over an algebraically closed field, the
endomorphisms of an object are the scalars if and only if the object is simple in the sense of
Mathlib (Schur's lemma and its converse). -/
theorem isSimpleObject_iff_simple_of_isSemisimple (X : C) : IsSimpleObject k X ↔ Simple X := by
  rw [isSimpleObject_iff_finrank]
  refine ⟨simple_of_finrank_end_eq_one k X, fun _ => ?_⟩
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  exact finrank_endomorphism_simple_eq_one k X

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalStructure C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **The dimension of a spherical fusion category.**  In an additive spherical category that is
locally finite and semisimple over an algebraically closed field, as a spherical fusion category
is, the dimension of the category is the sum of the squares of the dimensions of the chosen
representatives of the isomorphism classes of simple objects in the sense of Mathlib. -/
theorem IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass [IsAdditiveSpherical k C] :
    IsAdditiveSpherical.categoryDim k C =
      ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) :=
  IsAdditiveSpherical.categoryDim_eq_of_complete
    (fun a => (isSimpleObject_iff_simple_of_isSemisimple k a.rep).2 inferInstance)
    (fun _ _ h => SimpleClass.eq_of_nonempty_rep_iso h)
    (fun X hX => SimpleClass.exists_iso_rep X
      ((isSimpleObject_iff_simple_of_isSemisimple k X).1 hX))

end Fusion

section OfFusion

open CatLib.TensorCategory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalStructure C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A spherical fusion category is an additive spherical category. -/
theorem IsAdditiveSpherical.of_isFusion [TraceSpherical C] [h : AdmitsFusion k C] :
    IsAdditiveSpherical k C :=
  { algebraMap_bijective := AdmitsTensor.unit_scalars (k := k) (C := C)
    finite_hom := fun X Y => AdmitsLocallyFinite.finite_hom (k := k) X Y }

/-- For a spherical fusion category the additive category dimension agrees with
the intrinsic global dimension, independently of the chosen pivot. -/
theorem IsAdditiveSpherical.categoryDim_eq_globalDim [IsAlgClosed k] [AdmitsFusion k C]
    [IsAdditiveSpherical k C] :
    IsAdditiveSpherical.categoryDim k C = globalDim k C := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  rw [IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass, globalDim_eq_categoryDim]

end OfFusion

end CategoryTheory
