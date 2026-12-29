/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:13:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinkingAction
public import CatLib.FusionCategory.Frobenius.LinkingEquivalence
public import CatLib.FusionCategory.Frobenius.Transport

/-! # A linking multifusion presentation of every indecomposable finite semisimple module -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Linking
open CategoryTheory MonoidalCategory Limits BlockMorita LocalBlock
open Functor.OplaxMonoidal
open scoped CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion Local.diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096


open TwoCategory TwoCategory.ModCat MonoidalLeftAction
open scoped MonoidalLeftAction

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]

/-- Both endpoints and the ambient multifusion category are constructed
along with the two equivalences. -/
structure Presentation (C M : Type 1) [Category.{0} C] [Category.{0} M] [FusionCategory ℂ C]
    [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M] where
  A : Type 1
  [cat : Category.{0} A]
  [fusion : MultifusionCategory ℂ A]
  U : A
  V : A
  [leftSimple : Simple U]
  [rightSimple : Simple V]
  u : Retract U (𝟙_ A)
  v : Retract V (𝟙_ A)
  link : ModuleLink C M u v

attribute [instance] Presentation.cat Presentation.fusion Presentation.leftSimple Presentation.rightSimple

section
variable {N S : Modules C} [SimpleObject N]
    (x : Point (regular ℂ C) S) (y : Point N S)
    (h : IsZero (x.i ≫ y.p))
    {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    (E : (S ⟶ S) ≌ A) [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal]

include h in
def assemble : Presentation C N.carrier := by
  let : SimpleObject (regular ℂ C) := (simple_regular_iff ℂ C).mpr (FusionCategory.simpleUnit ℂ)
  let := x.unit_simple E
  let := y.unit_simple E
  let := Equivalence.inverseLinear (R := ℂ) (regularHom N)
  let : (regularHom N).inverse.Additive := Functor.additive_of_preserves_binary_products _
  let b := (regularEnd ℂ C).trans (x.equiv x E)
  let o := (regularHom N).symm.trans (x.equiv y E)
  refine {
    A := A, U := x.unit E, V := y.unit E, u := x.cut E, v := y.cut E,
    link := {
      distinct := x.distinct y E h, base := b, objects := o,
      baseLinear := ?_, baseMonoidal := ?_, objectsLinear := ?_, objectsAdditive := ?_,
      action := fun X m => (x.equiv y E).functor.mapIso (action N X m) ≪≫
        x.product y E _ _ } }
  · exact inferInstanceAs (((regularEnd ℂ C).functor ⋙ (x.equiv x E).functor).Linear ℂ)
  · infer_instance
  · exact inferInstanceAs ((regularHom N).inverse ⋙ (x.equiv y E).functor).Additive
  · exact inferInstanceAs (((regularHom N).inverse ⋙ (x.equiv y E).functor).Linear ℂ)

end

variable (N : Modules C) [SimpleObject N]

def family : Bool → Modules C
  | false => regular ℂ C
  | true => N

/-- Use the category of module endofunctors of C ⊕ N. The transport is
only to put the morphisms in the universes of the linear tensor product. -/
def present : Presentation C N.carrier := by
  let D := family N
  let S := sum D
  let x : Point (regular ℂ C) S := point D false
  let y : Point N S := point D true
  have h : IsZero (x.i ≫ y.p) := offDiagonal D false true (by decide)
  let := endMultifusion ℂ S
  apply Classical.choice
  obtain ⟨A,c,f,E,lin,⟨mon⟩⟩ := MultifusionCategory.exists_standard_model ℂ (S ⟶ S)
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨assemble x y h E⟩

variable {M : Type 1} [Category.{0} M] [Abelian M] [Linear ℂ M]
    [FiniteAbelianCategory ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Nonempty (SimpleClass M)]

/-- The linking category is obtained from the action. -/
def canonical (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m) : Presentation C M := by
  let := simple irr ss
  exact present (ModCat.of ℂ C M ss)

end CatLib.Frobenius.Linking
