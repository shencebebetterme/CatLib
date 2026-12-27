/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:34:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FreeRigid.Freeness

@[expose] public section

/-! # Morphisms of the free rigid category as explicit planar isotopy classes

A polygonal diagram with fixed input and output words determines a morphism by sweeping
its vertices. Every morphism has a standard drawing, and the fibers of the sweep are exactly
the planar isotopy classes. Drawing side by side or stacking therefore computes composition
or tensor product in the rigid word category.
-/

namespace CatLib.Autonomous.Diagram

open CategoryTheory MonoidalCategory WordCat

variable {S : Signature}

/-- Diagrams with prescribed boundary words. -/
abbrev Between (X Y : Obj S.wordSig) :=
  {D : Diagram S // D.dom = X.as ∧ D.cod = Y.as}

/-- Planar isotopy restricted to the specified source and target. -/
def isotopySetoid (X Y : Obj S.wordSig) : Setoid (Between X Y) where
  r D D' := D.val.PlanarIsotopic D'.val
  iseqv := ⟨fun _ => Relation.EqvGen.refl _, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

variable {X Y Z X' Y' : Obj S.wordSig}

/-- Sweeping a diagram produces an arrow in the word category. -/
noncomputable def read (D : Between X Y) : X ⟶ Y :=
  homMk ⟨D.val.sweep, by
    have h := D.val.isPath_sweep
    rw [D.property.1, D.property.2] at h
    exact h⟩

theorem rep_read (D : Between X Y) : Rep (read D) D.val :=
  rep_homMk _ D.property.1 D.property.2 rfl

/-- A pair of diagrams represents the same arrow precisely when they are planar isotopic. -/
theorem read_eq_iff (D D' : Between X Y) :
    read D = read D' ↔ D.val.PlanarIsotopic D'.val := by
  refine ⟨fun h => ?_, fun h => h.homMk_sweep_eq _ _⟩
  exact Rep.planarIsotopic std (fun _ _ he => he.homMk_sweep_eq)
    (fun A => A.exists_planarIsotopic_std) (fun hw hs => std_planarIsotopic_of_step hw hs)
    (fun hw => std_sweep hw) (rep_read D) (h.symm ▸ rep_read D')

/-- Isotopy classes of drawings with fixed boundary give the hom-set of the free category. -/
noncomputable def isotopyEquivHom (X Y : Obj S.wordSig) :
    Quotient (isotopySetoid X Y) ≃ (X ⟶ Y) :=
  Equiv.ofBijective (Quotient.lift read fun D D' h => (read_eq_iff D D').mpr h) <| by
    constructor
    · intro a b
      induction a, b using Quotient.inductionOn₂ with
      | _ D D' => exact fun h => Quotient.sound ((read_eq_iff D D').mp h)
    · intro f
      obtain ⟨w, rfl⟩ : ∃ w : Word X Y, homMk w = f := Quot.exists_rep f
      let D : Between X Y :=
        ⟨std X.as w.slabs, std_dom w.isPath, std_cod w.isPath⟩
      exact ⟨Quotient.mk _ D, (rep_read D).eq
        (rep_homMk w D.property.1 D.property.2 (std_sweep w.isPath))⟩

@[simp] theorem isotopyEquivHom_mk (D : Between X Y) :
    isotopyEquivHom X Y (Quotient.mk _ D) = read D := rfl

theorem read_comp (D : Between X Y) (E : Between Y Z) (F : Between X Z)
    (h : F.val.IsComp D.val E.val) : read F = read D ≫ read E :=
  (rep_read F).eq (Rep.comp (fun A _ _ h => h.sweep_eq A.isPath_sweep)
    (rep_read D) (rep_read E) h)

theorem read_tensor (D : Between X Y) (E : Between X' Y')
    (F : Between (X ⊗ X') (Y ⊗ Y')) (h : F.val.IsTensor D.val E.val) :
    read F = read D ⊗ₘ read E :=
  (rep_read F).eq (Rep.tensor isPath_sweep (fun _ _ _ h => h.homMk_sweep_eq)
    (rep_read D) (rep_read E) h)

end CatLib.Autonomous.Diagram
