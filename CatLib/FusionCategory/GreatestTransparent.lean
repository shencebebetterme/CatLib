/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:13:09 +08:00
-/
module

public import CatLib.FusionCategory.TransparentQuotient
public import CatLib.FusionCategory.CondensableAdjunction
public import CatLib.FusionCategory.EtaleCharacters

/-! # The greatest transparent connected étale algebra

The induced algebra of a weakly terminal braided quotient contains
every transparent connected étale algebra up to an algebra embedding.
Conversely, this order property detects weak terminality. The order is
on isomorphism classes and does not specify unique embeddings.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory TensorFunctor
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

universe u v w
variable {k : Type w} [Field k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [BraidedCategory C]
    {D : Type*} [Category.{v} D] [FusionCategory k D] [BraidedCategory D]

namespace CondensableAlgebraClass

/-- The carrier lies in the Müger center. -/
def Transparent : CondensableAlgebraClass k C → Prop :=
  Quotient.lift (fun A : (condensableAlgebras k C).FullSubcategory =>
    ∀ X, Centralizes X A.obj.X) (by
      rintro A B ⟨e⟩
      let i := ((condensableAlgebras k C).ι ⋙ Mon.forget C).mapIso e
      exact propext ⟨fun h X => (h X).of_iso_right i, fun h X => (h X).of_iso_right i.symm⟩)

@[simp] theorem transparent_of {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) :
    (of h).Transparent ↔ ∀ X, Centralizes X A := Iff.rfl

end CondensableAlgebraClass

open CondensableAlgebraClass
variable [IsAlgClosed k]

variable [CharZero k] {Q : C ⥤ D} [Q.Braided] [Q.Additive] [Q.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : Q ⊣ R) [a.IsMonoidal]

include a in
/-- Every weakly terminal quotient induces the greatest transparent class. -/
theorem IsWeaklyTerminalBraidedQuotient.isGreatest_induced
    (h : IsWeaklyTerminalBraidedQuotient k Q) :
    IsGreatest {x : CondensableAlgebraClass k C | x.Transparent}
      (of (induced_condensable (k := k) a)) := by
  refine ⟨(transparent_of _).mpr (induced_transparent a),?_⟩
  intro x
  induction x using Quotient.inductionOn with
  | h A =>
    intro tr
    have et : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
    obtain ⟨f⟩ := hom_induced_of_isSum a (A := A.obj) et.1 et.not_isZero (h.etale_kernel et.1 tr)
    exact ⟨ObjectProperty.homMk f⟩

include a in
/-- A greatest induced class forces weak terminality because each
inclusion of induced algebras supplies a factorization. -/
theorem IsDominant.weaklyTerminal_iff_isGreatest_induced (d : IsDominant Q) :
    IsWeaklyTerminalBraidedQuotient k Q ↔
      IsGreatest {x : CondensableAlgebraClass k C | x.Transparent}
        (of (induced_condensable (k := k) a)) := by
  refine ⟨fun h => h.isGreatest_induced a, ?_⟩
  intro h
  refine ⟨d,?_⟩
  intro B cat fus br F bf ad lin dom
  let := SimpleClass.fintype k C
  obtain ⟨S,⟨b⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k F
  let := b.rightAdjointLaxMonoidal
  exact (dom.factor_iff_induced_le b d a).mpr
    (h.2 ((transparent_of _).mpr (induced_transparent b)))

/-- There is a greatest transparent connected étale class, without any
chosen quotient or adjunction in the statement. -/
theorem CondensableAlgebraClass.exists_greatest_transparent (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C] [FusionCategory k C]
    [BraidedCategory C] :
    ∃ x, IsGreatest {y : CondensableAlgebraClass k C | y.Transparent} x := by
  obtain ⟨B,cat,fus,U,br,ad,lin,w⟩ := IsWeaklyTerminalBraidedQuotient.exists k C
  let := SimpleClass.fintype k C
  obtain ⟨R,⟨b⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k U
  let := b.rightAdjointLaxMonoidal
  exact ⟨_,w.isGreatest_induced b⟩

/-- Among transparent connected étale classes maximality and greatestness
coincide. -/
theorem CondensableAlgebraClass.maximal_transparent_iff (x : CondensableAlgebraClass k C) :
    Maximal Transparent x ↔ IsGreatest {y | y.Transparent} x := by
  obtain ⟨y,hy⟩ := exists_greatest_transparent k C
  exact ⟨fun h => ⟨h.1, fun _ hz => (hy.2 hz).trans (h.2 hy.1 (hy.2 h.1))⟩,
    fun h => ⟨h.1, fun _ hy _ => h.2 hy⟩⟩

include a in
/-- It suffices for the induced algebra to be maximal within the
transparent connected étale classes. -/
theorem IsDominant.weaklyTerminal_iff_maximal_induced (d : IsDominant Q) :
    IsWeaklyTerminalBraidedQuotient k Q ↔
      Maximal Transparent (of (induced_condensable (k := k) a)) :=
  (d.weaklyTerminal_iff_isGreatest_induced a).trans (maximal_transparent_iff _).symm

end CatLib
