/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:10:22 +08:00
-/
module

public import CatLib.FusionCategory.Witt.MinimalDimension
public import CatLib.FusionCategory.Finiteness.BraidedClasses
public import CatLib.Classification.Invariant

/-! # Braided classification of anisotropic families by their Witt classes -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Model k}

/-- Anisotropic representatives are classified by equality in the Witt group. -/
theorem class_eq_iff_braided (x : IsCompletelyAnisotropic k X.C)
    (y : IsCompletelyAnisotropic k Y.C) :
    classOf X = classOf Y ↔ Nonempty (LinearBraidedEquivalence k X.C Y.C) :=
  ⟨fun e => anisotropic_unique e x y,fun ⟨e⟩ => of_equivalence e⟩

/-- The family relation forgets all choices except the braided tensor category. -/
abbrev modelEquivalence (P : Model k → Prop) : Setoid {X // P X} :=
  LinearBraidedEquivalence.familySetoid k (fun X : {X // P X} => X.val.C)

theorem anisotropic_classified (P : Model k → Prop)
    (a : ∀ X, P X → IsCompletelyAnisotropic k X.C) :
    ClassifiedBy (modelEquivalence P) (fun X => classOf X.val)
      (fun x => ∃ X, P X ∧ classOf X = x) where
  exists_iff _ := ⟨fun ⟨X,p,e⟩ => ⟨⟨X,p⟩,e⟩,fun ⟨X,e⟩ => ⟨X.val,X.property,e⟩⟩
  equiv_iff X Y := (class_eq_iff_braided (X:=X.val) (Y:=Y.val)
    (a _ X.property) (a _ Y.property)).symm

/-- Realized values indexed by unique normal forms. -/
def representedClasses {I : Type*} {P : Model k → Prop} (f : I → Model k)
    (p : ∀ i, P (f i)) (u : ∀ X, P X → ∃! i, classOf X = classOf (f i)) :
    I ≃ {x : WittGroup k // ∃ X, P X ∧ classOf X = x} := by
  refine Equiv.ofBijective (fun i => ⟨classOf (f i),_,p i,rfl⟩) ⟨?_,?_⟩
  · intro i j h
    exact (u _ (p i)).unique rfl (congrArg Subtype.val h)
  rintro ⟨_,X,h,rfl⟩
  obtain ⟨i,e,_⟩ := u X h
  exact ⟨i,Subtype.ext e.symm⟩

omit [IsAlgClosed k] [CharZero k] in
/-- Transport unique normal forms along a braided equivalence, allowing
different universes for the input and the chosen representatives. -/
theorem unique_model_of_equivalence {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {I : Type*} (f : I → Model k)
    (e : LinearBraidedEquivalence k C X.C)
    (u : ∃! i, Nonempty (LinearBraidedEquivalence k X.C (f i).C)) :
    ∃! i, Nonempty (LinearBraidedEquivalence k C (f i).C) := by
  have t (i : I) :
      Nonempty (LinearBraidedEquivalence k C (f i).C) ↔
        Nonempty (LinearBraidedEquivalence k X.C (f i).C) :=
    ⟨fun ⟨v⟩ => ⟨e.symm.trans v⟩,fun ⟨v⟩ => ⟨e.trans v⟩⟩
  simpa only [t] using u

end CatLib.Witt
