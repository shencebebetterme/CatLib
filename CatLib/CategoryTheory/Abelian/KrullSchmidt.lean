/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:10:46 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Fitting
public import Mathlib.Logic.Equiv.Option

/-! # Krull–Schmidt uniqueness (EGNO 1.5.7)

Project one indecomposable summand onto each summand of the second
decomposition. Locality forces one of these projections to be invertible.
Delete the two corresponding summands and repeat.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]

namespace KrullSchmidt

/-- Exchange of complements. If the composite from a subobject of `X`
to a quotient of `Y` across an isomorphism is invertible, then the kernel
on the right maps isomorphically to the cokernel on the left. -/
private theorem exchange {A B D E X Y : C} (e : X ≅ Y)
    (i : A ⟶ X) (p : X ⟶ B) (z : i ≫ p = 0) (left : (ShortComplex.mk i p z).Exact)
    (k : D ⟶ Y) (q : Y ⟶ E) (w : k ≫ q = 0) (right : (ShortComplex.mk k q w).Exact)
    [Mono i] [Epi p] [Mono k] [Epi q] [IsIso (i ≫ e.hom ≫ q)] :
    IsIso (k ≫ e.inv ≫ p) := by
  rw [isIso_iff_mono_and_epi]
  constructor
  · apply Preadditive.mono_of_cancel_zero
    intro T a ha
    obtain ⟨b, hb⟩ := left.lift' (a ≫ k ≫ e.inv) (by simpa using ha)
    change b ≫ i = a ≫ k ≫ e.inv at hb
    have h : b = 0 := by
      apply (cancel_mono (i ≫ e.hom ≫ q)).1
      rw [← Category.assoc, hb]
      simp [w]
    apply (cancel_mono (k ≫ e.inv)).1
    rw [← hb, h, zero_comp, zero_comp]
  · apply Preadditive.epi_of_cancel_zero
    intro T a ha
    obtain ⟨b, hb⟩ := right.desc' (e.inv ≫ p ≫ a) (by simpa using ha)
    change q ≫ b = e.inv ≫ p ≫ a at hb
    have h : b = 0 := by
      apply (cancel_epi (i ≫ e.hom ≫ q)).1
      simp [hb, reassoc_of% z]
    apply (cancel_epi (e.inv ≫ p)).1
    rw [Category.assoc, ← hb, h, comp_zero, comp_zero]

variable {I J : Type} [Fintype I] [Fintype J] {V : I → C} {W : J → C}

/-- Delete matching rows and columns of an isomorphism of biproducts. -/
private theorem delete (e : ⨁ V ≅ ⨁ W) (i : I) (j : J)
    [IsIso (biproduct.ι V i ≫ e.hom ≫ biproduct.π W j)] :
    Nonempty ((⨁ Subtype.restrict (· ≠ i) V) ≅ ⨁ Subtype.restrict (· ≠ j) W) := by
  let p := biproduct.toSubtype V (· ≠ i)
  let k := biproduct.fromSubtype W (· ≠ j)
  have ep : Epi p := epi_of_epi_fac (biproduct.fromSubtype_toSubtype V (· ≠ i))
  have mk : Mono k := mono_of_mono_fac (biproduct.fromSubtype_toSubtype W (· ≠ j))
  have h := exchange e (biproduct.ι V i) p (by simp [p])
    (ShortComplex.exact_of_g_is_cokernel _ (biproduct.isColimitToSubtype V i))
    k (biproduct.π W j) (by simp [k])
    (ShortComplex.exact_of_f_is_kernel _ (biproduct.isLimitFromSubtype W j))
  exact ⟨(asIso (k ≫ e.inv ≫ p)).symm⟩

/-- A diagonal entry of the identity is a sum of composites through the
other summands. At least one composite is a unit in the local endomorphism ring. -/
private theorem match_summand (e : ⨁ V ≅ ⨁ W) (i : I) (hi : Indecomposable (V i))
    [IsLocalRing (End (V i))] (hW : ∀ j, Indecomposable (W j)) :
    ∃ j, IsIso (biproduct.ι V i ≫ e.hom ≫ biproduct.π W j) := by
  let a := biproduct.ι V i ≫ e.hom
  let b := e.inv ≫ biproduct.π V i
  let r (j : J) := End.of ((a ≫ biproduct.π W j) ≫ biproduct.ι W j ≫ b)
  have total : ∑ j, r j = 1 := by
    apply End.ext
    rw [End.sum_asHom, End.one_asHom]
    calc
      _ = a ≫ (∑ j, biproduct.π W j ≫ biproduct.ι W j) ≫ b := by
        simp only [r, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 _ := by simp [a, b]
  obtain ⟨j, _, unit⟩ := IsLocalRing.exists_of_isUnit_sum (total ▸ isUnit_one : IsUnit (∑ j, r j))
  have iso : IsIso ((a ≫ biproduct.π W j) ≫ biproduct.ι W j ≫ b) :=
    (isUnit_iff_isIso (r j)).mp unit
  refine ⟨j, ?_⟩
  rw [← Category.assoc]
  exact isIso_of_retract_of_indecomposable (hW j) hi.1 _ (biproduct.ι W j ≫ b)

/-- Uniqueness for biproducts of indecomposables, assuming local endomorphism
rings on the first side only. -/
theorem uniqueness (e : ⨁ V ≅ ⨁ W) (hV : ∀ i, Indecomposable (V i))
    (hW : ∀ j, Indecomposable (W j)) (loc : ∀ i, IsLocalRing (End (V i))) :
    ∃ σ : I ≃ J, ∀ i, Nonempty (V i ≅ W (σ i)) := by
  generalize hn : Fintype.card I = n
  induction n using Nat.strong_induction_on generalizing I J with
  | h n ih =>
    rcases isEmpty_or_nonempty I with empty | ne
    · have z : IsZero (⨁ V) := by
        rw [IsZero.iff_id_eq_zero]
        exact biproduct.hom_ext _ _ fun i => isEmptyElim i
      have : IsEmpty J := ⟨fun j => (hW j).1 (IsZero.of_epi (e.hom ≫ biproduct.π W j) z)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _, fun i => isEmptyElim i⟩
    obtain ⟨i⟩ := ne
    obtain ⟨j, iso⟩ := match_summand e i (hV i) hW
    obtain ⟨d⟩ := delete e i j
    have lt : Fintype.card {x // x ≠ i} < n :=
      (Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (by simp)).trans_eq hn
    obtain ⟨s, hs⟩ := ih _ lt d (fun x => hV x.val) (fun y => hW y.val) (fun x => loc x.val) rfl
    refine ⟨(Equiv.optionSubtypeNe i).symm.trans
      (s.optionCongr.trans (Equiv.optionSubtypeNe j)), fun x => ?_⟩
    by_cases hx : x = i
    · subst x
      simpa using (show Nonempty (V i ≅ W j) from
        ⟨asIso (biproduct.ι V i ≫ e.hom ≫ biproduct.π W j)⟩)
    · simpa [Equiv.optionSubtypeNe_symm_of_ne hx] using hs ⟨x, hx⟩

end KrullSchmidt

/-- EGNO 1.5.7, uniqueness. Two finite decompositions of a finite-length
object into indecomposables agree up to reindexing and isomorphism. -/
theorem HasFiniteLength.indecomposable_decomposition_unique {X : C} (finite : HasFiniteLength X)
    {I J : Type} [Fintype I] [Fintype J] {V : I → C} {W : J → C}
    (e : X ≅ ⨁ V) (f : X ≅ ⨁ W)
    (hV : ∀ i, Indecomposable (V i)) (hW : ∀ j, Indecomposable (W j)) :
    ∃ σ : I ≃ J, ∀ i, Nonempty (V i ≅ W (σ i)) :=
  KrullSchmidt.uniqueness (e.symm ≪≫ f) hV hW fun i =>
    (finite.of_mono (biproduct.ι V i ≫ e.inv)).isLocalRing_end (hV i)

end CatLib
