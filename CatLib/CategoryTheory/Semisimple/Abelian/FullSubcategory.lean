/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Recognition
/-
Full subcategories of semisimple categories that are stable under direct summands and
finite direct sums.
-/
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract

@[expose] public section
open CatLib
/-! # Full subcategories of semisimple categories -/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib.TensorCategory

universe w v u

section Lift

variable {C : Type u} [Category.{v} C] [Preadditive C] (K : ObjectProperty C)

/-- The morphism of `C` under a finite sum of morphisms of a full subcategory is the sum
of the morphisms under the terms. -/
theorem fullSubcategory_sum_hom {α : Type*} (s : Finset α) {X Y : K.FullSubcategory}
    (f : α → (X ⟶ Y)) : (∑ a ∈ s, f a).hom = ∑ a ∈ s, (f a).hom :=
  K.ι.map_sum f s

/-- An object of a full subcategory is a zero object as soon as it is one in the ambient
category. -/
theorem isZero_fullSubcategory {X : K.FullSubcategory} (h : IsZero X.obj) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  ext
  exact (IsZero.iff_id_eq_zero _).1 h

/-- A morphism of a full subcategory that is non-zero is non-zero in the ambient
category. -/
theorem fullSubcategory_hom_ne_zero {X Y : K.FullSubcategory} {t : X ⟶ Y} (ht : t ≠ 0) :
    t.hom ≠ 0 := fun h => ht (by ext; exact h)

/-- A Schur class of the ambient category restricts to a Schur class of every full
subcategory. -/
theorem schur_fullSubcategory (Q : C → Prop)
    (schur : ∀ {S T : C}, Q S → Q T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    {S T : K.FullSubcategory} (hS : Q S.obj) (hT : Q T.obj) (t : S ⟶ T) (ht : t ≠ 0) :
    IsIso t :=
  (K.isIso_hom_iff t).1 (schur hS hT t.hom (fullSubcategory_hom_ne_zero K ht))

/-- A direct sum decomposition, in the ambient category, of an object of a full
subcategory that is stable under retracts is a direct sum decomposition in the
subcategory: the summands belong to it. -/
theorem exists_bicone_fullSubcategory [K.IsStableUnderRetracts] (Q : C → Prop)
    (X : K.FullSubcategory)
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, Q (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X.obj ≅ b.pt)) :
    ∃ (n : ℕ) (S : Fin n → K.FullSubcategory) (b : Bicone S),
      (∀ a, Q (S a).obj) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := h
  have hpt : K b.pt := K.prop_of_iso φ X.property
  have hK : ∀ a, K (S a) := fun a => ObjectProperty.IsStableUnderRetracts.of_bicone K S b hpt a
  let S' : Fin n → K.FullSubcategory := fun a => ⟨S a, hK a⟩
  let b' : Bicone S' :=
    { pt := ⟨b.pt, hpt⟩
      π := fun a => K.homMk (b.π a)
      ι := fun a => K.homMk (b.ι a)
      ι_π := fun a a' => by
        ext
        by_cases h : a = a'
        · subst h
          rw [dite_eq_left rfl]
          exact bicone_ι_π_self b a
        · rw [dite_eq_right h]
          exact bicone_ι_π_ne b h }
  refine ⟨n, S', b', hS, ⟨isBilimitOfTotal b' ?_⟩, ⟨K.isoMk φ⟩⟩
  ext
  rw [fullSubcategory_sum_hom]
  exact IsBilimit.total hb

end Lift

section Schur

variable {C : Type u} [Category.{v} C] [Preadditive C] (K : ObjectProperty C)
  [K.IsStableUnderRetracts] (Q : C → Prop)

/-- In the situation of `exists_abelian_fullSubcategory_of_schur` the full subcategory is
semisimple. -/
theorem isSemisimple_fullSubcategory_of_schur
    (schur : ∀ {S T : C}, Q S → Q T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, K X → ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, Q (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    HasSimpleBiproducts K.FullSubcategory :=
  isSemisimple_of_schur K.FullSubcategory (fun Y => Q Y.obj)
    (schur_fullSubcategory K Q schur)
    fun X => exists_bicone_fullSubcategory K Q X (hdec X.obj X.property)

end Schur

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (K : ObjectProperty C) [K.IsStableUnderRetracts] (Q : C → Prop)

omit [K.IsStableUnderRetracts] in
/-- The morphism spaces of a full subcategory are finite dimensional when those of the
ambient category are. -/
theorem finite_hom_fullSubcategory (X Y : K.FullSubcategory)
    (h : Module.Finite k (X.obj ⟶ Y.obj)) : Module.Finite k (X ⟶ Y) :=
  Module.Finite.equiv (InducedCategory.homLinearEquiv (R := k) (X := X) (Y := Y)).symm

/-- In the situation of `isLocallyFinite_fullSubcategory_of_schur`, if the non-zero
objects of `Q` are listed up to isomorphism by a finite list, the full subcategory is
finite. -/
theorem isFiniteAbelian_fullSubcategory_of_schur [HasFiniteBiproducts C]
    [K.IsClosedUnderFiniteProducts]
    (schur : ∀ {S T : C}, Q S → Q T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hfin : ∀ S T : C, Q S → Q T → Module.Finite k (S ⟶ T))
    (hdec : ∀ X : C, K X → ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, Q (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    {m : ℕ} (R : Fin m → C) (hR : ∀ A : C, Q A → IsZero A ∨ ∃ j, Nonempty (A ≅ R j)) :
    AdmitsFiniteAbelian k K.FullSubcategory := by
  classical
  have : HasFiniteBiproducts K.FullSubcategory := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨m', ⟨e⟩⟩ : ∃ m', Nonempty ({j : Fin m // K (R j)} ≃ Fin m') :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  refine isFiniteAbelian_of_schur k (fun Y : K.FullSubcategory => Q Y.obj)
    (schur_fullSubcategory K Q schur)
    (fun S T hS hT => finite_hom_fullSubcategory k K S T (hfin _ _ hS hT))
    (fun X => exists_bicone_fullSubcategory K Q X (hdec X.obj X.property))
    (fun t : Fin m' => (⟨R (e.symm t).1, (e.symm t).2⟩ : K.FullSubcategory)) fun A hA => ?_
  rcases hR A.obj hA with h0 | ⟨j, ⟨φ⟩⟩
  · exact Or.inl (isZero_fullSubcategory K h0)
  · have hj : K (R j) := K.prop_of_iso φ A.property
    refine Or.inr ⟨e ⟨j, hj⟩, ⟨K.isoMk (φ ≪≫ eqToIso ?_)⟩⟩
    rw [Equiv.symm_apply_apply]

end Linear

section Classes

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (K : ObjectProperty C) [K.IsStableUnderRetracts]

/-- In a locally finite semisimple category, an object of a full subcategory stable under
retracts is simple in the subcategory exactly when it is simple in the ambient
category. -/
theorem simple_fullSubcategory_iff [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]
    (X : K.FullSubcategory) : Simple X ↔ Simple X.obj := by
  have hdec := exists_cover_of_forall_bicone (fun Y : K.FullSubcategory => Simple Y.obj)
    fun Y => exists_bicone_fullSubcategory K (fun Z => Simple Z) Y
      (CatLib.HasSimpleBiproducts.decompose Y.obj)
  have schur := fun {S T : K.FullSubcategory} =>
    schur_fullSubcategory K (fun Z => Simple Z) (isIso_of_simple_of_isLocallyFinite k)
      (S := S) (T := T)
  constructor
  · intro hX
    obtain ⟨S, hS, ⟨φ⟩⟩ :=
      exists_iso_of_simple (fun Y : K.FullSubcategory => Simple Y.obj) schur hdec X
    have : Simple S.obj := hS
    exact Simple.of_iso (X := X.obj) (Y := S.obj) (K.ι.mapIso φ.symm)
  · intro hX
    refine simple_of_schur (fun Y : K.FullSubcategory => Simple Y.obj) schur hdec hX fun h0 => ?_
    apply Simple.not_isZero X.obj
    rw [IsZero.iff_id_eq_zero] at h0 ⊢
    exact congrArg InducedCategory.Hom.hom h0

/-- A full subcategory of a locally finite semisimple category that is stable under
retracts is semisimple. -/
theorem isSemisimple_fullSubcategory [AdmitsLocallyFinite k C] [HasSimpleBiproducts C] :
    HasSimpleBiproducts K.FullSubcategory :=
  isSemisimple_fullSubcategory_of_schur K (fun Z => Simple Z)
    (isIso_of_simple_of_isLocallyFinite k) fun X _ => CatLib.HasSimpleBiproducts.decompose X

variable [K.IsClosedUnderFiniteProducts]

/-- A full subcategory of a finite semisimple category that is stable under retracts and
finite direct sums is a finite abelian category. -/
theorem isFiniteAbelian_fullSubcategory [AdmitsFiniteAbelian k C] [HasSimpleBiproducts C] :
    AdmitsFiniteAbelian k K.FullSubcategory := by
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨m, R, -, hR⟩ := AdmitsFiniteAbelian.simple_representatives (k := k) (C := C)
  exact isFiniteAbelian_fullSubcategory_of_schur k K (fun Z => Simple Z)
    (isIso_of_simple_of_isLocallyFinite k)
    (fun S T _ _ => AdmitsLocallyFinite.finite_hom S T)
    (fun X _ => CatLib.HasSimpleBiproducts.decompose X) R fun A hA => Or.inr (hR A hA)

end Classes

section Tensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (K : ObjectProperty C)

/-- If the endomorphisms of an object of a full subcategory are the scalars in the ambient
category, they are the scalars in the subcategory. -/
theorem bijective_algebraMap_end_fullSubcategory (X : K.FullSubcategory)
    (h : Function.Bijective (algebraMap k (End X.obj))) :
    Function.Bijective (algebraMap k (End X)) := by
  have key : ∀ a : k, End.of (algebraMap k (End X) a).asHom.hom = algebraMap k (End X.obj) a := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl
  constructor
  · intro a b hab
    apply h.1
    rw [← key, ← key, hab]
  · intro f
    obtain ⟨a, ha⟩ := h.2 (End.of f.asHom.hom)
    exact ⟨a, End.ext (K.hom_ext (congrArg End.asHom ((key a).trans ha)))⟩

variable [MonoidalCategory C] [K.IsMonoidal] [K.IsStableUnderRetracts]
  [K.IsClosedUnderFiniteProducts]

/-- A full subcategory of a multifusion category that contains the unit object, is stable
under tensor products, retracts and finite direct sums, and is rigid, is a multifusion
category. -/
theorem isMultifusion_fullSubcategory [h : AdmitsMultifusion k C]
    (hrigid : Nonempty (RigidCategory K.FullSubcategory)) :
    AdmitsMultifusion k K.FullSubcategory := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have h1 := isFiniteAbelian_fullSubcategory k K
  have h2 := isSemisimple_fullSubcategory k K
  have hadd : MonoidalPreadditive C := h.additive
  have hlin : MonoidalLinear k C := AdmitsMultitensor.monoidalLinear
  exact (AdmitsLocallyFinite.multitensor (k := k) (C := K.FullSubcategory)
    inferInstance hrigid inferInstance inferInstance).multifusion
    (AdmitsFiniteAbelian.finite_simples (k := k)) h2

end Tensor

end SemisimpleAbelian
