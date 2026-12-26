/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:37:30 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Kernel
public import CatLib.FusionCategory.MarkedEquivalence

/-! # Marked minimal extensions

Two markings of the fixed base are identified by a braided equivalence of
targets equipped with a monoidal natural isomorphism of the embeddings.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic

/-- A minimal nondegenerate extension with its embedding. -/
structure Extension (B : SuperWitt.Model ℂ) where
  X : Witt.Model ℂ
  i : LinearBraidedEmbedding ℂ B.C X.C
  minimal : SuperWitt.IsMinimalExtension B X i

namespace Extension
variable {B : SuperWitt.Model ℂ}

theorem extendsBase (M : Extension B) : Extends B M.X := ⟨M.i, M.minimal⟩

def setoid (B : SuperWitt.Model ℂ) : Setoid (Extension B) where
  r M N := M.i.Over N.i
  iseqv := ⟨fun _ => .refl _, fun e => e.symm, fun e f => e.trans f⟩

/-- Classes of algebraic minimal extensions over the specified base. -/
abbrev Classes (B : SuperWitt.Model ℂ) := Quotient (setoid B)

def cls (M : Extension B) : Classes B := Quotient.mk _ M

theorem cls_eq_iff {M N : Extension B} : M.cls = N.cls ↔ M.i.Over N.i :=
  Quotient.eq

/-- Choose a minimal extension using the existence theorem. -/
def origin (B : SuperWitt.Model ℂ) : Extension B :=
  let X := (exists_extension B).choose
  let h : Extends B X := (exists_extension B).choose_spec
  ⟨X, h.choose, h.choose_spec⟩

instance : Nonempty (Classes B) := ⟨(origin B).cls⟩

/-- The class of the ambient category, forgetting the marking. -/
def witt : Classes B → WittGroup ℂ := Quotient.lift (fun M => Witt.classOf M.X) (by
  intro M N h
  obtain ⟨e, _⟩ := (show M.i.Over N.i from h)
  exact Witt.of_equivalence e)

@[simp] theorem witt_cls (M : Extension B) : witt M.cls = Witt.classOf M.X := rfl

@[simp] theorem baseChange_witt (x : Classes B) :
    SuperWitt.baseChange ℂ (witt x) = SuperWitt.classOf B := by
  induction x using Quotient.ind with
  | _ M => exact M.extendsBase.baseChange

/-- The underlying Witt-class fiber of the extension problem. -/
abbrev Fiber (B : SuperWitt.Model ℂ) :=
  {x : WittGroup ℂ // SuperWitt.baseChange ℂ x = SuperWitt.classOf B}

def toFiber (x : Classes B) : Fiber B := ⟨witt x, baseChange_witt x⟩

theorem toFiber_surjective (B : SuperWitt.Model ℂ) :
    Function.Surjective (toFiber (B := B)) := by
  rintro ⟨x,h⟩
  obtain ⟨X,⟨i,hi⟩,e⟩ := (SuperWitt.baseChange_eq_classOf_iff B x).mp h
  exact ⟨cls ⟨X,i,hi⟩, Subtype.ext e⟩

end Extension
end CatLib.Fermionic
