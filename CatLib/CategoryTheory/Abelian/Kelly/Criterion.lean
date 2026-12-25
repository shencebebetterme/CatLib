/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:17:50 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Universal
public import CatLib.CategoryTheory.Abelian.Kelly.Detection
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Opposite


/-! # López Franco's criterion for Deligne's tensor product

[Theorem 18](https://arxiv.org/abs/1212.1545). For any model of the
tensor product of small finitely cocomplete linear categories, the
Deligne product exists precisely when that model is abelian. The proof
uses the opposite of the module category to compare the two universal
properties. It works over every commutative ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {k : Type u} [CommRing k]
  {C D P Q : Type u} [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [SmallCategory P] [SmallCategory Q]
  [Preadditive P] [Preadditive Q] [Linear k P] [Linear k Q]

/-- Existence of a small abelian category with the universal property
of Deligne's tensor product. -/
def HasDeligne (k : Type u) [CommRing k] (C D : Type u) [SmallCategory C] [SmallCategory D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] : Prop :=
  ∃ (A : Type u) (_ : SmallCategory A) (_ : Abelian A) (_ : Linear k A)
    (U : Birex k C D A), IsDeligne U

namespace IsKelly

variable [HasFiniteColimits P] [HasFiniteColimits Q] {T : Birex k C D P}
  (h : IsKelly T) {U : Birex k C D Q} (g : IsDeligne U)

include h g in
/-- Every right exact extension to a Deligne product is an equivalence. -/
theorem extension (F : Rex k P Q) (e : T.obj ⋙ F.obj ≅ U.obj) : F.obj.IsEquivalence := by
  have := h (ModuleCat.{u} k)ᵒᵖ
  have := g (ModuleCat.{u} k)ᵒᵖ
  have := triangle_equivalence T U F e (ModuleCat.{u} k)ᵒᵖ
  exact detect F

include h g in
/-- The two products agree by a linear equivalence carrying one
exterior product to the other. -/
theorem equivalent :
    ∃ E : P ≌ Q, E.functor.Linear k ∧ E.inverse.Linear k ∧
      Nonempty (T.obj ⋙ E.functor ≅ U.obj) := by
  obtain ⟨F,⟨e⟩⟩ := h.lift U
  have := h.extension g F e
  have : F.obj.asEquivalence.functor.Linear k := F.property.2
  exact ⟨F.obj.asEquivalence,this,inferInstance,⟨e⟩⟩

include h in
theorem abelian (d : HasDeligne k C D) : Nonempty (Abelian P) := by
  obtain ⟨A,c,a,l,U,g⟩ := d
  obtain ⟨E,_⟩ := h.equivalent g
  have : HasFiniteLimits P :=
    ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  exact ⟨abelianOfEquivalence E.functor⟩

include h in
/-- Theorem 18, for any choice of the finitely cocomplete tensor product.
The hypotheses on C and D can even be weakened to preadditivity and
linearity once such a product is supplied. -/
theorem criterion : HasDeligne k C D ↔ Nonempty (Abelian P) := by
  refine ⟨h.abelian,?_⟩
  rintro ⟨a⟩
  have : HasBinaryBiproducts P := HasBinaryBiproducts.of_hasBinaryCoproducts
  have hp : a.toPreadditive = ‹Preadditive P› := Subsingleton.elim _ _
  cases hp
  exact ⟨P,_,a,_,T,h.isDeligne⟩

end IsKelly

end CatLib.Kelly
