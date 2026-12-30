/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:31:10 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.PiExact
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Semisimple.Product

/-! # Finite abelian categories and dependent products

Composition length is bounded by adding the lengths in all coordinates.
A family of projective separators is a projective separator of the product.
Finite semisimplicity agrees with the existing Schur decomposition criterion.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.PiAbelian
open CatLib Limits
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {M : I → Type*} [∀ i, Category (M i)] [∀ i, Abelian (M i)]

theorem projective (P : ∀ i, M i) [∀ i, Projective (P i)] : Projective P where
  factors f g hg := by
    have := (epi_iff g).mp hg
    exact ⟨fun i => Projective.factorThru (f i) (g i),
      funext fun i => Projective.factorThru_comp (f i) (g i)⟩

theorem separator (P : ∀ i, M i) (h : ∀ i, IsSeparator (P i)) : IsSeparator P := by
  classical
  refine (Preadditive.isSeparator_iff P).mpr fun {X Y} f hf => funext fun i => ?_
  refine (Preadditive.isSeparator_iff (P i)).mp (h i) (f i) fun g => ?_
  let t : P ⟶ X := _root_.Pi.single (M := fun j => P j ⟶ X j) i g
  have eq : t i ≫ f i = 0 := congrFun (hf t) i
  simpa [t] using eq

variable (k : Type*) [Field k] [∀ i, Linear k (M i)] [Finite I]

scoped instance locallyFinite [∀ i, LocallyFinite k (M i)] :
    LocallyFinite k (∀ i, M i) where
  hom_finite X Y := inferInstanceAs (Module.Finite k (∀ i, X i ⟶ Y i))
  finite_length X := by
    classical
    let := Fintype.ofFinite I
    let s (Y : ∀ i, M i) (i : I) := (LocallyFinite.finite_length (k := k) (Y i)).some
    apply HasFiniteLength.of_measure (fun Y => ∑ i, (s Y i).length) _ _ X
    · intro Y nz
      obtain ⟨i, h⟩ : ∃ i, ¬ IsZero (Y i) := by
        by_contra! e
        exact nz ((IsZero.iff_id_eq_zero _).mpr (funext fun i =>
          (IsZero.iff_id_eq_zero _).mp (e i)))
      have pos {Z : M i} (t : ObjectCompositionSeries Z) (nz : ¬ IsZero Z) :
          0 < t.length := by
        cases t with
        | zero z => exact (nz z).elim
        | snoc S _ _ prev => simp [ObjectCompositionSeries.length, ObjectCompositionSeries.factors]
      exact (pos (s Y i) h).trans_le (Finset.single_le_sum (f := fun j => (s Y j).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    · intro S hS
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (congrArg Multiset.card (ObjectCompositionSeries.factors_shortExact k
        (S.map (Pi.eval M i)) (hS.map_of_exact (Pi.eval M i))
        (s S.X₁ i) (s S.X₂ i) (s S.X₃ i))).trans (Multiset.card_add _ _)

variable [∀ i, FiniteAbelianCategory k (M i)]

scoped instance finiteAbelian : FiniteAbelianCategory k (∀ i, M i) := by
  choose P hP gen using fun i => FiniteAbelianCategory.exists_projective_separator (C := M i) k
  have := projective P
  exact FiniteAbelianCategory.ofProjectiveSeparator k P (separator P gen)

include k in
/-- An object in a finite product of finite semisimple categories has
a finite simple decomposition, also for the empty product. -/
theorem semisimple (ss : ∀ i, ∀ X : M i, CatLib.IsFiniteSemisimple X) (X : ∀ i, M i) :
    CatLib.IsFiniteSemisimple X := by
  have := Linear.IsFiniteSemisimple.pi fun i =>
    Linear.IsFiniteSemisimple.of_finiteAbelian k (M i) (ss i)
  exact (hasSimpleBiproduct_iff X).mp (HasSimpleBiproducts.decompose X)

end CategoryTheory.PiAbelian
