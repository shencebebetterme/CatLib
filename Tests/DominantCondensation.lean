/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:27:56 +08:00
-/
import CatLib.FusionCategory.DominantLifting
import CatLib.FusionCategory.DominantSequential

/-! # Condensation in two stages under a dominant braided functor -/

open CatLib CatLib.TensorFunctor CatLib.CondensableAlgebraClass CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Additive] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]
    (dom : IsDominant F)

include a dom

example :
    letI := (induced_condensable (k := k) a).1.1
    ∃ (E : LinearBraidedEquivalence k D (LocalModules (R.mapMon.obj (Mon.trivial D)).X))
      (e : R ≅ E.equiv.functor ⋙ LocalModules.forget (R.mapMon.obj (Mon.trivial D)).X),
      e.hom.IsMonoidal :=
  dom.exists_forgetIso a

omit [F.Additive] in
example {B : D} [MonObj B] (h : IsEtaleAlgebraObject B) :
    letI := h.1
    letI := (h.rightAdjoint (k := k) a).1
    Nonempty (LinearBraidedEquivalence k (LocalModules B)
      (LocalModules (R.mapMon.obj (Mon.mk B)).X)) :=
  dom.localModules_rightAdjoint a h

example {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A)
    (le : of (induced_condensable (k := k) a) ≤ of ha) :
    letI := ha.1.1
    ∃ (B : D) (_ : MonObj B) (h : IsConnectedEtaleAlgebraObject k B),
      letI := h.1.1
      Nonempty (LinearBraidedEquivalence k (LocalModules B) (LocalModules A)) ∧
      (IsMax (of h) ↔ IsMax (of ha)) := by
  let := ha.1.1
  obtain ⟨x, hx⟩ := (show of ha ∈ Set.range (rightAdjoint a) by
    rw [dom.rightAdjoint_range a]
    exact le)
  induction x using Quotient.inductionOn with
  | h B =>
    have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
    let := hb.1.1
    let := (hb.rightAdjoint a).1.1
    obtain ⟨i⟩ := (of_eq_of_iff (hb.rightAdjoint a) ha).mp hx
    let f : A ⟶ (R.mapMon.obj B.obj).X := i.inv.hom
    have : IsMonHom f := i.inv.isMonHom_hom
    have : IsIso f := (Mon.forget C).map_isIso i.inv
    let E := dom.localModuleImage (k := k) a hb.1
    refine ⟨B.obj.X, B.obj.mon, hb, ⟨E.trans (LocalModules.restrictionEquivalence k f)⟩, ?_⟩
    rw [← hx]
    exact (dom.isMax_rightAdjoint_iff a (of hb)).symm

example (h : IsCompletelyAnisotropic k D) (x : CondensableAlgebraClass k C)
    (le : of (induced_condensable (k := k) a) ≤ x) :
    x = of (induced_condensable (k := k) a) :=
  le_antisymm (((dom.isMax_induced_iff a).mpr h) le) le
