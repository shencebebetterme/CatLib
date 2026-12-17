/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:08:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.OrbitSplitting
public import CatLib.TensorCategory.Module.DualExactAction
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-!
# Internal direct sums of multitensor categories

For the regular left action, the complement of a union of simple orbits
is again a union of orbits. If the original summand is a two-sided tensor
ideal, rigidity implies that its complement is also a two-sided ideal.
This upgrades the module decomposition of EGNO 7.6.7 to the internal
tensor decomposition used in EGNO 4.1.1 and 7.12.9.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

section Definitions

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]

/-- A full Serre subcategory closed under tensoring on either side by
arbitrary objects of the ambient category. -/
structure IsSerreTensorIdeal (S : ObjectProperty C) : Prop extends S.IsSerreClass where
  tensor_left (A X : C) (hX : S X) : S (A ⊗ X)
  tensor_right (X A : C) (hX : S X) : S (X ⊗ A)

variable (C) in
/-- EGNO 4.1.1, in the internal direct sum formulation. In every splitting
into two disjoint Serre tensor ideals, one ideal consists of zero objects.
Here disjoint means that the only objects common to the two ideals are zero.
This forces both mixed tensor products and both mixed Hom spaces to vanish,
the latter by `hom_eq_zero_of_disjoint_classes`. Each object must split as
a binary biproduct of objects of the indicated summands. -/
def IsIndecomposableMultitensorCategory : Prop :=
  ∀ (S T : ObjectProperty C), IsSerreTensorIdeal S → IsSerreTensorIdeal T →
    (∀ X, S X → T X → IsZero X) →
    (∀ X, ∃ A B, S A ∧ T B ∧ Nonempty (X ≅ A ⊞ B)) →
    (∀ X, S X → IsZero X) ∨ (∀ X, T X → IsZero X)

end Definitions

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]

/-- A Serre class in a finite-length category is determined by membership of
the simple representatives. -/
theorem eq_simpleSupportIn_of_serre {M : Type*} [Category* M] [Abelian M]
    [Linear k M] [LocallyFinite k M] (S : ObjectProperty M) [S.IsSerreClass] :
    S = simpleSupportIn {i : SimpleClass M | S i.rep} := by
  funext X
  apply propext
  constructor
  · rintro s i ⟨A, m, p, _, _⟩
    exact S.prop_of_epi p (S.prop_of_mono m s)
  · obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
    induction s with
    | zero z => exact fun _ => S.prop_of_isZero z
    | snoc T ex simple _ ih =>
      intro ht
      obtain ⟨a, b⟩ := ((simpleSupportIn _).prop_iff_of_shortExact ex).mp ht
      refine S.prop_X₂_of_shortExact ex (ih a) ?_
      let e := SimpleClass.repOfIso T.X₃
      exact S.prop_of_iso e (b (SimpleClass.of T.X₃) ⟨_, e.hom, 𝟙 _, inferInstance, inferInstance⟩)

namespace IsSerreTensorIdeal
variable {S : ObjectProperty C} (hs : IsSerreTensorIdeal S)

include hs

/-- Split off the tensor ideal and show that the complementary summand
is stable under both tensor actions. -/
theorem exists_complement :
    ∃ T : ObjectProperty C, IsSerreTensorIdeal T ∧
      (∀ X, S X → T X → IsZero X) ∧
      (∀ X, ∃ A B, S A ∧ T B ∧ Nonempty (X ≅ A ⊞ B)) := by
  let := hs.toIsSerreClass
  let := regularLinearModuleCategory k (C := C)
  have regular : IsExactModuleAction C C := fun P _ X => projective_tensor_right P X
  let I := {i : SimpleClass C | S i.rep}
  have eq : S = simpleSupportIn I := eq_simpleSupportIn_of_serre k S
  have stable : IsActionStableSet C I := by
    apply isActionStableSet_of_isModuleSubcategory
    rw [← eq]
    exact hs.tensor_left
  let T := simpleSupportIn Iᶜ
  have disj (X : C) (x : S X) (y : T X) : IsZero X :=
    simpleSupportIn_disjoint k disjoint_compl_right X (eq ▸ x) y
  have split (X : C) : ∃ A B, S A ∧ T B ∧ Nonempty (X ≅ A ⊞ B) := by
    rw [eq]
    exact stable.split k regular X
  refine ⟨T, ?_, disj, split⟩
  refine { toIsSerreClass := inferInstance, tensor_left :=
    (stable.compl k regular).isModuleSubcategory k, tensor_right := ?_ }
  intro X A x
  obtain ⟨B, Y, b, y, ⟨e⟩⟩ := split (X ⊗ A)
  let p := e.hom ≫ biprod.fst
  let t := tensorRightHomLinearEquiv k X A (Aᘁ) B
  have z : t p = 0 := hom_eq_zero_of_disjoint_classes
    (fun W t s => disj W s t) x (hs.tensor_right _ _ b) _
  have zp : p = 0 := t.injective (z.trans (map_zero t).symm)
  have zb := IsZero.of_epi_eq_zero p zp
  exact T.prop_of_iso e.symm (T.prop_biprod (T.prop_of_isZero zb) y)

/-- In an indecomposable finite multitensor category every two-sided
Serre tensor ideal is zero or contains every object. -/
theorem zero_or_all (hc : IsIndecomposableMultitensorCategory C) :
    (∀ X, S X → IsZero X) ∨ (∀ X, S X) := by
  obtain ⟨T, ht, disj, split⟩ := hs.exists_complement k
  let := hs.toIsSerreClass
  refine (hc S T hs ht disj split).imp_right ?_
  intro hz X
  obtain ⟨A, B, a, b, ⟨e⟩⟩ := split X
  exact S.prop_of_iso e.symm (S.prop_biprod a (S.prop_of_isZero (hz B b)))

end IsSerreTensorIdeal
end CatLib
