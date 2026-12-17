/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:31:44 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Coradical
public import CatLib.CategoryTheory.Abelian.Fitting
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.Order.Minimal

/-! # Existence of the socle and its layers (EGNO §§1.13, 4.12)

For a finite-length object, ascending chains of subobjects stabilize. The sum
of two semisimple subobjects is again semisimple since it is a quotient of
their biproduct. A maximal such subobject therefore contains all the others,
and is the sum of all simple subobjects.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C] {X : C}

/-- A proper inclusion strictly increases composition length, so an object
of finite length satisfies the ascending chain condition. -/
theorem HasFiniteLength.isNoetherianObject (finite : HasFiniteLength X) :
    IsNoetherianObject X := by
  let s (S : Subobject X) := (finite.of_mono S.arrow).some
  let l (S : Subobject X) := (s S).length
  have strict : StrictMono l := by
    intro S T h
    let i := Subobject.ofLE S T h.le
    have proper : ¬ IsIso i := fun hi =>
      h.ne (Subobject.eq_of_comm (asIso i) (Subobject.ofLE_arrow h.le))
    obtain ⟨t, lt⟩ := (s T).exists_shorter_of_mono i proper
    exact lt_of_eq_of_lt (congrArg Multiset.card ((s S).jordanHolder t)) lt
  rw [isNoetherianObject_iff_not_strictMono]
  intro f hf
  exact Nat.not_succ_le_self (l ⊤)
    (((strict.comp hf).id_le (l ⊤ + 1)).trans (strict.monotone le_top))

/-- The sum of semisimple subobjects is semisimple, including when the
two summands have a nonzero intersection. -/
theorem HasFiniteLength.semisimple_sup (finite : HasFiniteLength X)
    {S T : Subobject X} (hS : IsFiniteSemisimple (S : C)) (hT : IsFiniteSemisimple (T : C)) :
    IsFiniteSemisimple ((S ⊔ T : Subobject X) : C) := by
  let f := coprod.desc S.arrow T.arrow
  have h := (hS.biprod hT).of_iso (biprod.isoCoprod _ _).symm
  exact (h.quotient (factorThruImage f) (finite.of_mono (image.ι f))).1.of_iso
    (Subobject.supIsoImage S T)

/-- The greatest semisimple subobject of a finite-length object exists. -/
theorem HasFiniteLength.exists_greatest_semisimple (finite : HasFiniteLength X) :
    ∃ S : Subobject X, IsGreatest {T : Subobject X | IsFiniteSemisimple (T : C)} S := by
  let P (T : Subobject X) := IsFiniteSemisimple (T : C)
  have bot : P ⊥ := by
    let V : Fin 0 → C := Fin.elim0
    have z : IsZero (⨁ V) := (IsZero.iff_id_eq_zero _).mpr
      (biproduct.hom_ext _ _ fun j => j.elim0)
    have h := IsZero.of_mono_eq_zero (⊥ : Subobject X).arrow Subobject.bot_arrow
    exact (IsFiniteSemisimple.of_simples V fun j => j.elim0).of_iso (h.iso z)
  have := finite.isNoetherianObject
  obtain ⟨S, hs, maximal⟩ := exists_maximal_of_wellFoundedGT P ⟨⊥, bot⟩
  refine ⟨S, hs, ?_⟩
  intro T hT
  exact le_sup_right.trans (maximal (finite.semisimple_sup hs hT) le_sup_left)

/-- The greatest semisimple subobject and the least upper bound of the
simple subobjects coincide. Only the ambient object needs finite length. -/
theorem HasFiniteLength.exists_semisimple_socle (finite : HasFiniteLength X) :
    ∃ S : Subobject X, IsSocle S ∧ IsFiniteSemisimple (S : C) := by
  obtain ⟨S, hs, upper⟩ := finite.exists_greatest_semisimple
  refine ⟨S, ?_, hs⟩
  rw [← Subobject.mk_arrow S]
  apply IsFiniteSemisimple.isSocle_mk hs
  intro T hT
  rw [Subobject.mk_arrow]
  exact upper (IsFiniteSemisimple.of_simple _)

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]
include k

/-- The socle exists in every locally finite abelian category (EGNO 1.13.1). -/
theorem exists_semisimple_socle (X : C) :
    ∃ S : Subobject X, IsSocle S ∧ IsFiniteSemisimple (S : C) :=
  (LocallyFinite.finite_length (k := k) X).exists_semisimple_socle

/-- The subobject characterized by the socle universal property is semisimple. -/
theorem IsSocle.semisimple {S : Subobject X} (h : IsSocle S) : IsFiniteSemisimple (S : C) := by
  obtain ⟨T, ht, ss⟩ := exists_semisimple_socle k X
  exact h.unique ht ▸ ss

/-- Stage `n` exists for every `n`, by taking the socle of the preceding
quotient as in formula (1.10). -/
theorem IsSocleLayer.exists_layer (X : C) (n : ℕ) : ∃ S : Subobject X, IsSocleLayer X n S := by
  induction n with
  | zero => exact ⟨⊥, .zero⟩
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨W, hW, _⟩ := exists_semisimple_socle k (cokernel S.arrow)
    exact ⟨_, hS.succ W hW⟩

end CatLib
