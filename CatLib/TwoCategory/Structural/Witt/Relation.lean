/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:23:54 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Witt.Action

/-! # Witt equivalence detected on a module bicategory

Use a braided central action of the folded product `X ⊠ Yʳᵉᵛ` on a fusion
category `D`. We ask that the induced action on the regular `Z(D)`-module
give a local equivalence. This criterion involves the functors and module
transformations on the regular object. It is stable under composition
of relations and yields exactly the ordinary Witt group. No identification
of this relation with Morita equivalence of general fusion 2-categories
is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural
open CategoryTheory Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- A central action of the folded product on a fusion category `D`. -/
structure CentralAction (X Y : Witt.Model k) where
  D : Type (u+1)
  [cat : Category.{u} D]
  [fusion : FusionCategory k D]
  F : (X.tensor Y.reverse).C ⥤ (Witt.center k D).C
  [braided : F.Braided]
  [additive : F.Additive]
  [linear : F.Linear k]

attribute [instance] CentralAction.cat CentralAction.fusion CentralAction.braided
  CentralAction.additive CentralAction.linear

namespace CentralAction
variable {X Y : Witt.Model k} (a : CentralAction X Y)

/-- The pseudofunctor from the delooping of the folded product acts
on the regular module by right translations. -/
def representation := action k a.F

/-- Every module endofunctor of the regular object is realized and
module transformations are exactly the maps in the folded product. -/
def Complete : Prop :=
  ∀ i j, (a.representation.mapFunctor i j).IsEquivalence

theorem complete_iff : a.Complete ↔ a.F.IsEquivalence := by
  rw [← translate_iff k]
  exact ⟨fun h => h (MonoidalSingleObj.star _) (MonoidalSingleObj.star _), fun h _ _ => h⟩

/-- A complete action generates every finite semisimple module category
over the center by a single 2-condensation. -/
def embedding (h : a.Complete) :
    CondensationEmbedding (MonoidalSingleObj (X.tensor Y.reverse).C)
      (ModCat.{u,u+1} k (Witt.center k a.D).C) :=
  actionEmbedding k a.F (h (MonoidalSingleObj.star _) (MonoidalSingleObj.star _))

theorem generates (h : a.Complete) :
    Generates (a.representation.obj (MonoidalSingleObj.star _)) :=
  (a.embedding h).generates

/-- The local inverse on module endofunctors recovers a braided
equivalence with the center, preserving the original central action. -/
def equivalence (h : a.Complete) :
    LinearBraidedEquivalence k (X.tensor Y.reverse).C (Witt.center k a.D).C := by
  let := a.complete_iff.mp h
  exact { equiv := a.F.asEquivalence, braided := a.braided,
          additive := a.additive, linear := a.linear }

end CentralAction

/-- Related presentations admit a complete action on a common regular
center module, with the second braiding reversed. -/
def Related (X Y : Witt.Model k) : Prop := ∃ a : CentralAction X Y, a.Complete

theorem related_iff (X Y : Witt.Model k) :
    Related X Y ↔ Witt.classOf X = Witt.classOf Y := by
  rw [Witt.class_eq_iff_isCenter]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a.D, a.cat, a.fusion, ⟨a.equivalence h⟩⟩
  · rintro ⟨D, cat, fusion, ⟨e⟩⟩
    let a : CentralAction X Y := {
      D := D, F := e.equiv.functor, braided := e.braided,
      additive := e.additive, linear := e.linear }
    exact ⟨a, a.complete_iff.mpr e.equiv.isEquivalence_functor⟩

theorem related_iff_lagrangian (X Y : Witt.Model k) :
    Related X Y ↔ HasLagrangian (X.tensor Y.reverse) :=
  (related_iff X Y).trans (Witt.class_eq_iff_lagrangian_product X Y)

/-- In particular any relation between anisotropic inputs gives
a linear braided equivalence of the original inputs. -/
theorem anisotropic {X Y : Witt.Model k} (e : Related X Y)
    (hx : IsCompletelyAnisotropic k X.C) (hy : IsCompletelyAnisotropic k Y.C) :
    Nonempty (LinearBraidedEquivalence k X.C Y.C) :=
  Witt.anisotropic_unique ((related_iff X Y).mp e) hx hy

def relation (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] : Setoid (Witt.Model k) where
  r := Related
  iseqv := {
    refl X := (related_iff X X).mpr rfl
    symm := fun h => (related_iff _ _).mpr ((related_iff _ _).mp h).symm
    trans := fun h e => (related_iff _ _).mpr
      (((related_iff _ _).mp h).trans ((related_iff _ _).mp e)) }

/-- Classes of nondegenerate presentations modulo complete central actions. -/
abbrev Classes (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] := Quotient (relation k)

def present (X : Witt.Model k) : Classes k := Quotient.mk _ X

/-- The comparison uses the existing additive Witt group. -/
def classify (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] : Classes k ≃ WittGroup k := by
  let f : Classes k → WittGroup k :=
    Quotient.lift Witt.classOf (fun _ _ e => (related_iff _ _).mp e)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ X =>
      induction b using Quotient.inductionOn with
      | _ Y => exact fun h => Quotient.sound ((related_iff X Y).mpr h)
  · intro c
    obtain ⟨X,rfl⟩ := Witt.classOf_surjective c
    exact ⟨present X, rfl⟩

@[simp] theorem classify_present (X : Witt.Model k) :
    classify k (present X) = Witt.classOf X := rfl

/-- The folded tensor product realizes addition on the action classes. -/
theorem classify_product (X Y : Witt.Model k) :
    classify k (present (X.tensor Y)) = classify k (present X) + classify k (present Y) :=
  Witt.tensor_class X Y

instance : AddCommGroup (Classes k) := (classify k).addCommGroup

def classifyAdd (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    Classes k ≃+ WittGroup k := (classify k).addEquiv

@[simp] theorem present_tensor (X Y : Witt.Model k) :
    present (X.tensor Y) = present X + present Y :=
  (classifyAdd k).injective ((classify_product X Y).trans
    ((classifyAdd k).map_add (present X) (present Y)).symm)

@[simp] theorem present_reverse (X : Witt.Model k) :
    present X.reverse = -present X :=
  (classifyAdd k).injective ((Witt.reverse_class X).trans
    ((classifyAdd k).map_neg (present X)).symm)

theorem zero_iff (X : Witt.Model k) : present X = 0 ↔ HasLagrangian X := by
  rw [← (classifyAdd k).map_eq_zero_iff]
  exact Witt.class_eq_zero_iff_hasLagrangian X

/-- Every action class admits a completely anisotropic representative,
unique up to linear braided equivalence. -/
theorem unique_anisotropic (a : Classes k) :
    ∃ X : Witt.Model k, IsCompletelyAnisotropic k X.C ∧ present X = a ∧
      ∀ Y : Witt.Model k, IsCompletelyAnisotropic k Y.C → present Y = a →
        Nonempty (LinearBraidedEquivalence k X.C Y.C) := by
  obtain ⟨X,hx,h,e⟩ := Witt.exists_unique_anisotropic (classify k a)
  exact ⟨X,hx,(classify k).injective h,fun Y hy q => e Y hy (congrArg (classify k) q)⟩

end CatLib.TwoCategory.Structural
