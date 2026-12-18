/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:40:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PointedRadical
public import CatLib.FusionCategory.CentralizerTransport
public import CatLib.CategoryTheory.Monoidal.InvertibleMap

/-! # Invariance of the join of minimal Tannakian subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

open FusionCenter
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

set_option quotPrecheck false
local notation "P" => invertibles k C
local notation "R" => (invertibles k C).centralizer
local notation "E" => invertibles k C ⊓ (invertibles k C).centralizer

/-- Characteristic with respect to all linear braided autoequivalences. -/
def Characteristic (S : Sub) : Prop :=
  ∀ e : LinearBraidedEquivalence k C C, comapEquivalence k e.equiv S = S

def socle (S : Sub) : Sub := sSup {T | S.MinimalEven T}

variable (e : LinearBraidedEquivalence k C C)
local notation "a" => comapEquivalence k e.equiv

omit [Fintype (SimpleClass C)] in
theorem preserves_even (S : Sub) : ((a) S).Tannakian ↔ S.Tannakian := by
  have sym : (a) S ≤ ((a) S).centralizer ↔ S ≤ S.centralizer := by
    rw [centralizer_comapEquivalence,(a).le_iff_le]
  constructor
  · intro h
    refine ⟨sym.mp h.1,fun X hx => ?_⟩
    let Y := e.equiv.inverse.obj X
    let u : e.equiv.functor.obj Y ≅ X := e.equiv.counitIso.app X
    have hy := (comapEquivalence_property k e.equiv S Y).mpr (S.property.prop_of_iso u.symm hx)
    have eq : drinfeldDimension k (e.equiv.functor.obj Y) = drinfeldDimension k X :=
      quantumDimension_conjugate k u _ _ (drinfeldIso_natural u.hom)
    rw [← eq,drinfeldDimension_map]
    exact h.2 Y hy
  · intro h
    refine ⟨sym.mpr h.1,fun X hx => ?_⟩
    rw [← drinfeldDimension_map k e.equiv.functor X]
    exact h.2 _ ((comapEquivalence_property k e.equiv S X).mp hx)

theorem characteristic_invertibles : Characteristic (P) := by
  intro e
  apply SetLike.ext
  intro i
  change (comapEquivalence k e.equiv (P)).mem i ↔ (P).mem i
  rw [← simple_rep,comapEquivalence_property]
  let F := e.equiv.functor
  let := simple_obj F i.rep
  have m : (P).property (F.obj i.rep) ↔ IsTensorInvertible (F.obj i.rep) := by
    constructor
    · intro h
      exact (show IsTensorInvertible (SimpleClass.of (F.obj i.rep)).rep from h _
        ⟨(SimpleClass.repOfIso _).hom,(isIso_iff_nonzero _).mp inferInstance⟩).of_iso
          (SimpleClass.repOfIso _)
    · intro h
      rw [invertibles_property]
      exact fun _ _ _ gen => gen _ h
  rw [m]
  change IsTensorInvertible (F.obj i.rep) ↔ IsTensorInvertible i.rep
  exact ⟨fun h => (h.map e.symm.equiv.functor).of_iso (e.equiv.unitIso.app i.rep).symm,
    fun h => h.map F⟩

omit [Fintype (SimpleClass C)] in
theorem Characteristic.centralizer {S : Sub} (h : S.Characteristic) : S.centralizer.Characteristic :=
  fun e => by rw [← centralizer_comapEquivalence,h e]

omit [Fintype (SimpleClass C)] in
theorem Characteristic.inf {S T : Sub} (h : S.Characteristic) (g : T.Characteristic) :
    (S ⊓ T).Characteristic := fun e => by rw [map_inf,h e,g e]

omit [Fintype (SimpleClass C)] in
theorem Characteristic.socle {S : Sub} (h : S.Characteristic) : S.socle.Characteristic := by
  intro e
  let b := comapEquivalence k e.equiv
  let p (T : Sub) := T ≤ S ∧ T.Tannakian ∧ T ≠ ⊥
  have test (T : Sub) : p (b T) ↔ p T := by
    have incl : b T ≤ S ↔ T ≤ S := by
      calc
        _ ↔ b T ≤ b S := by rw [show b S = S from h e]
        _ ↔ _ := b.le_iff_le
    exact and_congr incl (and_congr (preserves_even e T) (not_congr (show b T = ⊥ ↔ T = ⊥ by rw [← b.map_bot,b.injective.eq_iff,b.map_bot])))
  have eq (T : Sub) : S.MinimalEven (b T) ↔ S.MinimalEven T := by
    constructor
    · intro m
      exact ⟨(test _).mp m.1,fun U hu le =>
        b.le_iff_le.mp (m.2 ((test _).mpr hu) (b.monotone le))⟩
    · intro m
      refine ⟨(test _).mpr m.1,?_⟩
      intro U hu le
      obtain ⟨V,rfl⟩ := b.surjective U
      exact b.monotone (m.2 ((test _).mp hu) (b.le_iff_le.mp le))
  change b S.socle = S.socle
  apply le_antisymm
  · apply b.le_symm_apply.mp
    apply sSup_le
    exact fun T ht => b.le_symm_apply.mpr (le_sSup (show b T ∈ {U | S.MinimalEven U} from
      (eq T).mpr ht))
  · apply sSup_le
    intro T ht
    obtain ⟨U,rfl⟩ := b.surjective T
    exact b.monotone (le_sSup (show U ∈ {V | S.MinimalEven V} from (eq U).mp ht))

theorem socle_tannakian [CharZero k] (S : Sub)
    (comm : ∀ T U, S.MinimalEven T → S.MinimalEven U → T ≤ U.centralizer) :
    S.socle.Tannakian := by
  have incl {T : Sub} (t : S.MinimalEven T) : S.socle ≤ T.centralizer :=
    sSup_le fun _ h => comm _ _ h t
  have sym : S.socle ≤ S.socle.centralizer :=
    sSup_le fun T h => (T.le_centralizer_iff _).mpr (incl h)
  obtain ⟨A,_,tan,_,great⟩ := largest_even _ sym
  exact tan.of_le (sSup_le fun T h => great T (le_sSup h) (show S.MinimalEven T from h).1.2.1)

end CatLib.ClosedSimpleClasses
