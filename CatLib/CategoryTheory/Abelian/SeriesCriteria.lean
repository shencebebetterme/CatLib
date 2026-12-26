/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Abelian.Fitting
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-! # Quotients, extensions and chain conditions for finite length

All lengths in these arguments are the cardinalities of the multisets of
factors of `ObjectCompositionSeries`. Jordan–Hölder makes the choice of
series immaterial.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits

variable {C : Type*} [Category* C]

open ZeroObject in
/-- The one-step composition series `0 ⊂ X` of a simple object. -/
noncomputable def ObjectCompositionSeries.singleton [Preadditive C] [HasZeroObject C]
    (X : C) [Simple X] : ObjectCompositionSeries X :=
  let S := ShortComplex.mk (0 : (0 : C) ⟶ X) (𝟙 X) (by simp)
  .snoc S (ShortComplex.Splitting.ofIsZeroOfIsIso S (isZero_zero _) (by
    dsimp [S]; infer_instance)).shortExact inferInstance (.zero (isZero_zero C))

@[simp] theorem ObjectCompositionSeries.factors_singleton [Preadditive C] [HasZeroObject C]
    (X : C) [Simple X] :
    (ObjectCompositionSeries.singleton X).factors = {SimpleClass.of X} := rfl

theorem HasFiniteLength.of_simple [Preadditive C] [HasZeroObject C] (X : C) [Simple X] :
    HasFiniteLength X :=
  ⟨.singleton X⟩

variable [Abelian C] {X Y : C}

theorem HasFiniteLength.of_iso (h : HasFiniteLength X) (e : X ≅ Y) : HasFiniteLength Y :=
  ⟨(h.some.exists_of_iso e).choose⟩

/-- Induction by kernels of simple quotients. The kernel of a chosen
epimorphism need not be definitionally the penultimate object of a series. -/
theorem HasFiniteLength.induction_simple_quotient {P : C → Prop} (h : HasFiniteLength X)
    (zero : ∀ {Z : C}, IsZero Z → P Z)
    (step : ∀ {Y S : C} [Simple S] (p : Y ⟶ S) [Epi p], P (kernel p) → P Y) :
    P X := by
  obtain ⟨s⟩ := h
  generalize hn : s.length = n
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    cases s with
    | zero hz => exact zero hz
    | snoc T ex simple t =>
      have := ex.epi_g
      obtain ⟨u, hu⟩ := t.exists_of_iso
        (ex.fIsKernel.conePointUniqueUpToIso (limit.isLimit _))
      exact step T.g (ih _ (by rw [← hn]; simp [ObjectCompositionSeries.length,
        ObjectCompositionSeries.factors, hu]) u rfl)

/-- Cut off a simple quotient of `Y`. Pulling its kernel back along `p` gives
an epimorphism onto that kernel from a strictly shorter object. -/
theorem HasFiniteLength.of_epi (h : HasFiniteLength X) (p : X ⟶ Y) [Epi p] :
    HasFiniteLength Y := by
  obtain ⟨s⟩ := h
  generalize hn : s.length = n
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    by_cases hz : IsZero Y
    · exact .zero Y hz
    obtain ⟨Z, simple, q, epi⟩ := s.exists_simple_quotient p hz
    have ex : (ShortComplex.mk _ _ (kernel.condition q)).ShortExact :=
      { exact := ShortComplex.exact_kernel q }
    have ex' : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_kernel p }
    obtain ⟨_, _, _, _, right⟩ := ObjectCompositionSeries.restrict_exact _ ex _ _ _ ex'
    obtain ⟨t, ht⟩ := s.cut _ _ _ right
    have lt : t.length < n := by
      rw [← hn]
      simp [ObjectCompositionSeries.length, ht]
    exact .snoc (ih _ lt (pullback.snd p (kernel.ι q)) t rfl) ex simple

/-- Finite length is stable under extensions, subobjects and quotients. -/
theorem hasFiniteLength_iff_of_shortExact {S : ShortComplex C} (h : S.ShortExact) :
    HasFiniteLength S.X₂ ↔ HasFiniteLength S.X₁ ∧ HasFiniteLength S.X₃ := by
  have := h.mono_f
  have := h.epi_g
  exact ⟨fun a => ⟨a.of_mono S.f, a.of_epi S.g⟩, fun a => .extension h a.1 a.2⟩

/-- Strict inclusion strictly increases the number of factors. -/
theorem HasFiniteLength.strictMono_length (finite : HasFiniteLength X) :
    StrictMono (fun S : Subobject X => (finite.of_mono S.arrow).some.length) := by
  let s (S : Subobject X) := (finite.of_mono S.arrow).some
  intro S T h
  let i := Subobject.ofLE S T h.le
  have proper : ¬ IsIso i := fun hi =>
    h.ne (Subobject.eq_of_comm (asIso i) (Subobject.ofLE_arrow h.le))
  obtain ⟨t, lt⟩ := (s T).exists_shorter_of_mono i proper
  exact lt_of_eq_of_lt (congrArg Multiset.card ((s S).jordanHolder t)) lt

theorem HasFiniteLength.isArtinianObject (finite : HasFiniteLength X) :
    IsArtinianObject X := by
  rw [isArtinianObject_iff_not_strictAnti]
  intro f hf
  exact not_strictAnti_of_wellFoundedLT _ (finite.strictMono_length.comp_strictAnti hf)

theorem HasFiniteLength.isNoetherianObject (finite : HasFiniteLength X) :
    IsNoetherianObject X := by
  let l (S : Subobject X) := (finite.of_mono S.arrow).some.length
  have strict : StrictMono l := finite.strictMono_length
  rw [isNoetherianObject_iff_not_strictMono]
  intro f hf
  exact Nat.not_succ_le_self (l ⊤)
    (((strict.comp hf).id_le (l ⊤ + 1)).trans (strict.monotone le_top))

/-- In an abelian category, the quotient of an object by a maximal proper subobject is
simple. -/
theorem simple_cokernel_of_isCoatom {X : C} (M : Subobject X) (hM : IsCoatom M) :
    Simple (cokernel M.arrow) := by
  have hπ : cokernel.π M.arrow ≠ 0 := by
    intro h0
    have : Epi M.arrow := Abelian.epi_of_cokernel_π_eq_zero _ h0
    have : IsIso M.arrow := isIso_of_mono_of_epi _
    exact hM.1 (Subobject.eq_top_of_isIso_arrow M)
  refine ⟨fun {Y} f _ => ⟨fun hiso hf => hπ ?_, fun hf => ?_⟩⟩
  · have h1 : 𝟙 (cokernel M.arrow) = 0 := by
      rw [← IsIso.inv_hom_id f]
      exact (congrArg (fun t => inv f ≫ t) hf).trans comp_zero
    rw [← Category.comp_id (cokernel.π M.arrow), h1, comp_zero]
  · have hle : M ≤ Subobject.mk (pullback.snd f (cokernel.π M.arrow)) :=
      Subobject.le_mk_of_comm
        (pullback.lift 0 M.arrow (by rw [zero_comp, cokernel.condition]))
        (pullback.lift_snd _ _ _)
    rcases hM.le_iff.1 hle with htop | heq
    · have hiso : IsIso (pullback.snd f (cokernel.π M.arrow)) :=
        (Subobject.isIso_iff_mk_eq_top _).2 htop
      have hfac : (inv (pullback.snd f (cokernel.π M.arrow)) ≫
          pullback.fst f (cokernel.π M.arrow)) ≫ f = cokernel.π M.arrow := by
        rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
      have : Epi f := epi_of_epi_fac hfac
      exact isIso_of_mono_of_epi f
    · exfalso
      have h1 : pullback.snd f (cokernel.π M.arrow) ≫ cokernel.π M.arrow = 0 := by
        rw [← Subobject.ofMkLE_arrow (le_of_eq heq), Category.assoc, cokernel.condition,
          comp_zero]
      have h2 : pullback.fst f (cokernel.π M.arrow) ≫ f = 0 := by
        rw [pullback.condition, h1]
      exact hf ((cancel_epi (pullback.fst f (cokernel.π M.arrow))).1 (by rw [h2, comp_zero]))

/-- **The chain conditions imply finite length.** In an abelian category, an object that is
Artinian and Noetherian has a Jordan–Hölder series: by the ascending chain condition every
nonzero subobject has a maximal proper subobject, with simple quotient, and by the descending
chain condition passing to such subobjects reaches zero in finitely many steps. -/
theorem HasFiniteLength.of_chain_conditions (X : C)
    [IsArtinianObject X] [IsNoetherianObject X] : HasFiniteLength X := by
  have key : ∀ B : Subobject X, HasFiniteLength (B : C) := by
    intro B
    induction B using WellFoundedLT.induction with
    | ind B ih =>
      by_cases hB : IsZero (B : C)
      · exact HasFiniteLength.zero _ hB
      · have : IsNoetherianObject (B : C) := isNoetherianObject_of_mono B.arrow
        have : Nontrivial (Subobject (B : C)) := Subobject.nontrivial_of_not_isZero hB
        have : IsCoatomic (Subobject (B : C)) :=
          inferInstance
        obtain ⟨M, hM, -⟩ :=
          (eq_top_or_exists_le_coatom (⊥ : Subobject (B : C))).resolve_left bot_ne_top
        have hlt : Subobject.mk (M.arrow ≫ B.arrow) < B := by
          refine lt_of_le_of_ne (Subobject.mk_le_of_comm M.arrow rfl) fun heq => hM.1 ?_
          apply Subobject.map_obj_injective B.arrow
          calc (Subobject.map B.arrow).obj M
              = (Subobject.map B.arrow).obj (Subobject.mk M.arrow) := by
                rw [Subobject.mk_arrow]
            _ = Subobject.mk (M.arrow ≫ B.arrow) := Subobject.map_mk _ _
            _ = B := heq
            _ = (Subobject.map B.arrow).obj ⊤ := by rw [Subobject.map_top, Subobject.mk_arrow]
        exact .step M.arrow (cokernel.π M.arrow) (cokernel.condition _)
          inferInstance ⟨cokernelIsCokernel _⟩
          ((ih _ hlt).of_iso (Subobject.underlyingIso (M.arrow ≫ B.arrow)))
          (simple_cokernel_of_isCoatom M hM)
  exact (key ⊤).of_iso (asIso (⊤ : Subobject X).arrow)

theorem hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject (X : C) :
    HasFiniteLength X ↔ IsArtinianObject X ∧ IsNoetherianObject X :=
  ⟨fun h => ⟨h.isArtinianObject, h.isNoetherianObject⟩,
    fun ⟨_, _⟩ => HasFiniteLength.of_chain_conditions X⟩

end CatLib
