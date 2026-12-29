/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:08:34 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleRecognition
public import CatLib.FusionCategory.Morita.ClosedCenterPair

/-! # Faithfulness of the center on bimodule classes

Conjugation preserves the two central translations, while recovery from
the enveloping category reflects equivalence. Consequently the center
assignment is injective on classes of nonzero semisimple bimodules.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  linearModule rightAdd oppositeEnd_monoidalPreadditive oppositeEnd_monoidalLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
set_option synthInstance.maxSize 3072

universe v
variable (k : Type*) [Field k] (C D : Type v) [Category.{v} C] [Category.{v} D]
    [MultifusionCategory k C] [MultifusionCategory k D]

/-- The nonzero part of the category of finite semisimple bimodules. -/
abbrev NonzeroRepresentative :=
  { M : FiniteSemisimpleBimoduleCategory.{v,v} k C D // ∃ m : M.carrier, ¬ IsZero m }

def nonzeroSetoid : Setoid (NonzeroRepresentative k C D) where
  r M N := Nonempty (BimoduleCategoryEquivalence C D M.val.carrier N.val.carrier)
  iseqv := ⟨fun _ => ⟨BimoduleCategoryEquivalence.refl ..⟩, fun h => h.map BimoduleCategoryEquivalence.symm,
    fun h j => h.elim fun e => j.map e.trans⟩

/-- Equivalence classes of nonzero finite semisimple bimodule categories. -/
abbrev NonzeroClasses := Quotient (nonzeroSetoid k C D)

variable {k C D}

def nonzeroClass (M : NonzeroRepresentative k C D) : NonzeroClasses k C D :=
  Quotient.mk _ M

theorem nonzeroClass_eq_iff (M N : NonzeroRepresentative k C D) :
    nonzeroClass M = nonzeroClass N ↔
      Nonempty (BimoduleCategoryEquivalence C D M.val.carrier N.val.carrier) :=
  Quotient.eq

variable [IsAlgClosed k] [CharZero k]
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)

/-- The endofunctor category in functional composition order, with the
canonical central pair and its Deligne presentation. -/
def closedPair (M : NonzeroRepresentative k C D) : ClosedCenterPair k C D := by
  letI d := M.val.multifusion_oppositeEnd
  letI := d.rigid.some
  letI := AdmitsMultifusion.withDuals k (BimoduleFunctor C D M.val.carrier M.val.carrier)ᴹᵒᵖ
  exact { target := (BimoduleFunctor C D M.val.carrier M.val.carrier)ᴹᵒᵖ
          functor := M.val.centerPair
          closed := M.property.elim fun s nz => M.val.centerPair_closed hc hd s nz
          braided := M.val.centerPair_braided }

theorem closedPair_equivalent_iff (M N : NonzeroRepresentative k C D) :
    (closedPair hc hd M).IsEquivalent (closedPair hc hd N) ↔
      Nonempty (BimoduleCategoryEquivalence C D M.val.carrier N.val.carrier) := by
  constructor
  · rintro ⟨F, _, _, _, _, w⟩
    obtain ⟨m, hm⟩ := M.property
    exact M.val.equivalent_of_centerPair N.val hc hd m hm F w
  rintro ⟨e⟩
  let T := e.functor
  let : T.toFunctor.IsEquivalence := e.toEquivalence.isEquivalence_functor
  let : T.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : T.toFunctor.Linear k := M.val.functor_linear N.val T
  let H := (reversedEquivalence T.conjugation).functor
  let : H.Monoidal := show (reversedEquivalence T.conjugation).functor.Monoidal from inferInstance
  let : H.Additive := ⟨fun {_ _ f g} => congrArg Quiver.Hom.mop
    (T.conjugation.functor.map_add (f := f.unmop) (g := g.unmop))⟩
  let : H.Linear k := ⟨fun {_ _} f t => congrArg Quiver.Hom.mop
    (T.conjugation.functor.map_smul t f.unmop)⟩
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, centerPair_compare T⟩

/-- The center map on nonzero semisimple bimodule classes. -/
def centerPairMap : NonzeroClasses k C D → ClosedCenterPair.Classes k C D :=
  Quotient.map (closedPair hc hd) (fun M N h => (closedPair_equivalent_iff hc hd M N).mpr h)

@[simp] theorem centerPairMap_nonzeroClass (M : NonzeroRepresentative k C D) :
    centerPairMap hc hd (nonzeroClass M) = (closedPair hc hd M).classOf := rfl

theorem centerPairMap_injective : Function.Injective (centerPairMap (k := k) hc hd) := by
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | h M N => exact fun eq => (nonzeroClass_eq_iff M N).mpr <|
      (closedPair_equivalent_iff hc hd M N).mp <| (ClosedCenterPair.classOf_eq_iff _ _).mp eq

end CatLib.FiniteSemisimpleBimoduleCategory
