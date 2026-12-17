/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:21:46 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Product

/-! # Composition series in a product of abelian categories (EGNO 7.3.4)

First filter the first component with the second one zero, then keep the
first component fixed while filtering the second. This gives the sum of
the two lengths. No linearity is needed until the Hom-finiteness argument.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped CategoryTheory.Prod CatLib.AbelianProduct ZeroObject
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

namespace AbelianProduct

/-- A pair of short complexes in the two factors. -/
def shortComplex (S : ShortComplex C) (T : ShortComplex D) : ShortComplex (C × D) :=
  ShortComplex.mk (S.f ×ₘ T.f) (S.g ×ₘ T.g) (CategoryTheory.Prod.hom_ext S.zero T.zero)

/-- Short exact sequences in the two factors give a short exact sequence in the product. -/
theorem shortExact {S : ShortComplex C} {T : ShortComplex D}
    (hS : S.ShortExact) (hT : T.ShortExact) : (shortComplex S T).ShortExact := by
  have mf : Mono (shortComplex S T).f := (mono_iff _).mpr ⟨hS.mono_f, hT.mono_f⟩
  have eg : Epi (shortComplex S T).g := (epi_iff _).mpr ⟨hS.epi_g, hT.epi_g⟩
  exact .mk' (ShortComplex.exact_of_f_is_kernel _
    (isLimitKernel (shortComplex S T).zero hS.fIsKernel hT.fIsKernel)) mf eg

/-- A pair of zero objects is zero. -/
theorem isZero {X : C} {Y : D} (hX : IsZero X) (hY : IsZero Y) : IsZero (X,Y) :=
  (IsZero.iff_id_eq_zero _).mpr (CategoryTheory.Prod.hom_ext
    ((IsZero.iff_id_eq_zero _).mp hX) ((IsZero.iff_id_eq_zero _).mp hY))

/-- A simple in the first component remains simple when extended by zero. -/
theorem simple_fst {X : C} {Y : D} (hX : Simple X) (hY : IsZero Y) : Simple (X,Y) := by
  constructor
  intro Z f mf
  obtain ⟨m₁, m₂⟩ := (mono_iff f).mp mf
  have z : f.2 = 0 := hY.eq_zero_of_tgt _
  have i₂ := (IsZero.of_mono_eq_zero f.2 z).isIso hY f.2
  have iff : f ≠ 0 ↔ f.1 ≠ 0 := not_congr
    ⟨fun h => congrArg _root_.Prod.fst h, fun h => CategoryTheory.Prod.hom_ext h z⟩
  rw [isIso_prod_iff C D, and_iff_left i₂, Simple.mono_isIso_iff_nonzero, iff]

/-- A simple in the second component remains simple when extended by zero. -/
theorem simple_snd {X : C} {Y : D} (hX : IsZero X) (hY : Simple Y) : Simple (X,Y) := by
  constructor
  intro Z f mf
  obtain ⟨m₁, m₂⟩ := (mono_iff f).mp mf
  have z : f.1 = 0 := hX.eq_zero_of_tgt _
  have i₁ := (IsZero.of_mono_eq_zero f.1 z).isIso hX f.1
  have iff : f ≠ 0 ↔ f.2 ≠ 0 := not_congr
    ⟨fun h => congrArg _root_.Prod.snd h, fun h => CategoryTheory.Prod.hom_ext z h⟩
  rw [isIso_prod_iff C D, and_iff_right i₁, Simple.mono_isIso_iff_nonzero, iff]

/-- The short complex with identity inclusion and zero quotient. -/
def constantStep (X : C) : ShortComplex C := ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) comp_zero

theorem shortExact_constantStep (X : C) : (constantStep X).ShortExact := by
  exact .mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofId (0 : X ⟶ 0) rfl))
    (inferInstanceAs (Mono (𝟙 X))) ((isZero_zero C).epi _)

end AbelianProduct

open AbelianProduct

namespace ObjectCompositionSeries

/-- Filter the first component while a chosen zero object stays fixed in the second. -/
def prodZero {X : C} {Y : D} (s : ObjectCompositionSeries X) (hY : IsZero Y) :
    ObjectCompositionSeries (X,Y) := by
  induction s with
  | zero hX => exact .zero (AbelianProduct.isZero hX hY)
  | snoc S ex hs _ ih =>
    exact .snoc (shortComplex S (constantStep Y)) (shortExact ex (shortExact_constantStep Y))
      (simple_fst hs (isZero_zero D)) ih

/-- Concatenate the series in the two factors, keeping the other component fixed. -/
def prod {X : C} {Y : D} (s : ObjectCompositionSeries X) (t : ObjectCompositionSeries Y) :
    ObjectCompositionSeries (X,Y) := by
  induction t with
  | zero hY => exact s.prodZero hY
  | snoc T ex ht _ ih =>
    exact .snoc (shortComplex (constantStep X) T) (shortExact (shortExact_constantStep X) ex)
      (simple_snd (isZero_zero C) ht) ih

@[simp] theorem length_prodZero {X : C} {Y : D} (s : ObjectCompositionSeries X) (hY : IsZero Y) :
    (s.prodZero hY).length = s.length := by
  induction s with
  | zero => rfl
  | snoc S ex hs prev ih =>
    simpa [prodZero, length, factors] using ih

@[simp] theorem length_prod {X : C} {Y : D} (s : ObjectCompositionSeries X)
    (t : ObjectCompositionSeries Y) : (s.prod t).length = s.length + t.length := by
  induction t with
  | zero hY => exact s.length_prodZero hY
  | snoc T ex ht prev ih =>
    simpa only [prod, length, factors, Multiset.card_cons] using
      (congrArg (· + 1) ih).trans (Nat.add_assoc _ _ _)

end ObjectCompositionSeries

/-- Finite length is preserved under pairing objects in two abelian categories. -/
theorem HasFiniteLength.prod {X : C} {Y : D} (hX : HasFiniteLength X) (hY : HasFiniteLength Y) :
    HasFiniteLength (X,Y) := by
  obtain ⟨s⟩ := hX
  obtain ⟨t⟩ := hY
  exact ⟨s.prod t⟩

namespace AbelianProduct

/-- The product of locally finite k-linear abelian categories is locally finite. -/
scoped instance locallyFinite (k : Type*) [Field k] (C D : Type*) [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D] [LocallyFinite k C] [LocallyFinite k D] :
    LocallyFinite k (C × D) where
  hom_finite X Y := inferInstanceAs (FiniteDimensional k ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  finite_length X := (LocallyFinite.finite_length (k := k) X.1).prod
    (LocallyFinite.finite_length (k := k) X.2)

end AbelianProduct
end CatLib
