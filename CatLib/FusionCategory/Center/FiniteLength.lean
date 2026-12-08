module

public import CatLib.FusionCategory.Center.Abelian

public import CatLib.CategoryTheory.Abelian.CompositionFactors
public import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Tactic

/-! # Finite length of central objects

Measure a central object by the composition length of its underlying object.
A nonzero quotient with smallest possible measure is simple, and its kernel
has smaller measure than the original object.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CatLib

namespace CatLib.FusionCenter

variable {A : Type*} [Category* A] [Abelian A]

/-- An additive natural-number measure which detects nonzero objects bounds the
length of a composition series in any abelian category. -/
theorem finiteLength_of_measure (L : A → ℕ) (hpos : ∀ X, ¬ IsZero X → 0 < L X)
    (hadd : ∀ (S : ShortComplex A), S.ShortExact → L S.X₂ = L S.X₁ + L S.X₃)
    (X : A) : HasFiniteLength X := by
  classical
  have split_length {P Q : A} (p : P ⟶ Q) [Epi p] : L P = L (kernel p) + L Q :=
    hadd (ShortComplex.mk _ _ (kernel.condition p)) { exact := ShortComplex.exact_kernel p }
  generalize hn : L X = n
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hzero : IsZero X
    · exact ⟨.zero hzero⟩
    let Q (m : ℕ) := ∃ (Y : A) (p : X ⟶ Y), Epi p ∧ ¬ IsZero Y ∧ L Y = m
    have hex : ∃ m, Q m := ⟨L X, X, 𝟙 X, inferInstance, hzero, rfl⟩
    obtain ⟨Y, p, hp, hY, hm⟩ := Nat.find_spec hex
    have simple : Simple Y := simple_of_cosimple Y fun {Z} f _ => by
      constructor
      · intro hi hf
        exact hY (IsZero.of_mono_eq_zero f hf)
      · intro hf
        have hz : ¬ IsZero Z := fun h => hf (h.eq_zero_of_tgt f)
        have hmin : Nat.find hex ≤ L Z := Nat.find_min' hex ⟨Z, p ≫ f, inferInstance, hz, rfl⟩
        have hlen := split_length f
        have hk : IsZero (kernel f) := by
          by_contra hnz
          have := hpos _ hnz
          omega
        have : Mono f := (Preadditive.mono_iff_isZero_kernel f).mpr hk
        exact isIso_of_mono_of_epi f
    have hlt : L (kernel p) < n := by
      have := split_length p
      have := hpos Y hY
      omega
    obtain ⟨s⟩ := ih _ hlt (kernel p) rfl
    exact ⟨.snoc (ShortComplex.mk _ _ (kernel.condition p))
      { exact := ShortComplex.exact_kernel p } simple s⟩

/-- A faithful exact functor to a finite abelian category detects finite length. -/
theorem finiteLength_of_faithful_exact (k : Type*) [Field k] {B : Type*} [Category* B]
    [Abelian B] [Linear k B] [FiniteAbelianCategory k B] (F : A ⥤ B) [F.Additive]
    [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : A) :
    HasFiniteLength X := by
  classical
  let s (Y : A) := (LocallyFinite.finite_length (k := k) (F.obj Y)).some
  apply finiteLength_of_measure (fun Y => (s Y).length) _ _ X
  · intro Y hY
    have hFY : ¬ IsZero (F.obj Y) := by
      intro h
      apply hY
      rw [IsZero.iff_id_eq_zero]
      apply F.map_injective
      simpa using (IsZero.iff_id_eq_zero _).mp h
    have positive {Z : B} (t : ObjectCompositionSeries Z) (hz : ¬ IsZero Z) : 0 < t.length := by
      cases t with
      | zero h => exact (hz h).elim
      | snoc S _ _ prev => simp [ObjectCompositionSeries.length, ObjectCompositionSeries.factors]
    exact positive (s Y) hFY
  · intro S hS
    exact congrArg Multiset.card
      (ObjectCompositionSeries.factors_shortExact k (S.map F) (hS.map_of_exact F)
        (s S.X₁) (s S.X₂) (s S.X₃)) |>.trans (Multiset.card_add _ _)

end CatLib.FusionCenter

namespace CategoryTheory.Center

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [FiniteAbelianCategory k C]

/-- In the center of a rigid finite abelian category, every hom is finite dimensional
and every object admits a Jordan–Hölder filtration. -/
instance : LocallyFinite k (Center C) where
  hom_finite _ _ := inferInstance
  finite_length := CatLib.FusionCenter.finiteLength_of_faithful_exact k (forget C)

end CategoryTheory.Center
