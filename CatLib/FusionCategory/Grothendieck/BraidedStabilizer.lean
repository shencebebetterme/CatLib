/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:24:25 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.MarkingStabilizer
public import CatLib.FusionCategory.Grothendieck.RibbonMarking
public import CatLib.TensorCategory.Ribbon.Autoequivalence

/-! # Images of braided and ribbon autoequivalences on the markings

The action on labels factors through the underlying tensor autoequivalence.
The successive subgroups have images exactly the successive stabilizers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v w

namespace BraidedAutEquivClass

variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- The natural inclusion into the tensor autoequivalence group. -/
def forgetBraiding : BraidedAutEquivClass k C →* TensorAutEquivClass k C where
  toFun := Quotient.map (fun E => ⟨E.equiv.functor⟩) (fun _ _ e => e)
  map_one' := rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun _ _ => rfl

theorem forgetBraiding_injective : Function.Injective (forgetBraiding k C) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  exact fun _ _ e => Quotient.sound (Quotient.exact
    (s := LinearTensorAutoequivalence.setoid (k := k) (C := C)) e)

end BraidedAutEquivClass

namespace FusionTable
variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
  {unit dual} {h : t.Laws unit dual}

namespace BraidedRealization
variable (P : BraidedRealization.{u,v,w} k h)

/-- The simple label homomorphism restricted to braided autoequivalences. -/
def labelHom : BraidedAutEquivClass k P.C →* t.automorphisms :=
  P.toRealization.labelHom.comp (BraidedAutEquivClass.forgetBraiding k P.C)

theorem labelHom_of_eq_iff (E : LinearBraidedEquivalence k P.C P.C) (σ : t.automorphisms) :
    P.labelHom (BraidedAutEquivClass.of E) = σ ↔
      ∀ i, Nonempty (E.equiv.functor.obj (P.labels i).rep ≅ (P.labels (σ.val i)).rep) :=
  P.toRealization.labelHom_of_eq_iff ⟨E.equiv.functor⟩ σ

theorem labelHom_range :
    P.labelHom.range = MulAction.stabilizer t.automorphisms (Quotient.mk (markedSetoid k h) P) := by
  ext σ
  rw [MulAction.mem_stabilizer_iff,smul_mk_eq_iff_carries]
  constructor
  · rintro ⟨x,rfl⟩
    exact Quotient.inductionOn x fun E => ⟨E,(P.labelHom_of_eq_iff E _).mp rfl⟩
  · rintro ⟨E,m⟩
    exact ⟨BraidedAutEquivClass.of E,(P.labelHom_of_eq_iff E _).mpr m⟩

theorem labelHom_range_le : P.labelHom.range ≤ P.toRealization.labelHom.range :=
  fun _ ⟨x,e⟩ => ⟨BraidedAutEquivClass.forgetBraiding k P.C x,e⟩

end BraidedRealization

namespace RibbonRealization
variable (P : RibbonRealization.{u,v,w} k h)

/-- The label homomorphism on the subgroup preserving the chosen ribbon. -/
def labelHom : P.ribbon.autoSubgroup k →* t.automorphisms :=
  P.toBraidedRealization.labelHom.comp (P.ribbon.autoSubgroup k).subtype

theorem labelHom_range :
    P.labelHom.range = MulAction.stabilizer t.automorphisms (Quotient.mk (markedSetoid k h) P) := by
  ext σ
  rw [MulAction.mem_stabilizer_iff,smul_mk_eq_iff_carries,carries_iff_labels]
  constructor
  · rintro ⟨⟨x,t⟩,rfl⟩
    revert t
    refine Quotient.inductionOn x ?_
    intro E t
    exact ⟨E,(P.ribbon.of_mem_autoSubgroup E).mp t,fun i =>
      (P.toRealization.labelPermutation_apply P.toRealization E.equiv i).symm⟩
  · rintro ⟨E,t,e⟩
    refine ⟨⟨BraidedAutEquivClass.of E,(P.ribbon.of_mem_autoSubgroup E).mpr t⟩,?_⟩
    refine (P.toBraidedRealization.labelHom_of_eq_iff E σ).mpr fun i => ?_
    exact ⟨(SimpleClass.mapRepIso E.equiv.functor _).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (e i))⟩

theorem labelHom_range_le : P.labelHom.range ≤ P.toBraidedRealization.labelHom.range :=
  fun _ ⟨x,e⟩ => ⟨x.val,e⟩

end RibbonRealization
end FusionTable
end CatLib
