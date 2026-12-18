/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:03:05 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.AdjointAction
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.FusionCategory.Grading.Nilpotence
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # The kernel of a family of representations and its tensor closure -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory Category Limits
open scoped Classical FiniteGroupRepresentations
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
open scoped commutatorElement
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G]
local notation "D" => FDRep k G

variable [Finite G] [IsAlgClosed k] [NeZero (Nat.card G : k)]
local notation "F" => Action.forget (FGModuleCat k) G

/-- Fixing every vector, as opposed to having a fixed vector. -/
def fixedBy (g : G) : ObjectProperty D := fun X => operator X g = 𝟙 _

omit [IsAlgClosed k] in
theorem fixedBy.of_simple {g : G} {X Y : D} [Simple X] (i : X ⟶ Y) (ne : i ≠ 0)
    (h : fixedBy g Y) : fixedBy g X := by
  obtain ⟨p,t⟩ := (IsMultifusionCategory.semisimple (k := k) Y).simple_map_retract ne
  have m : i.hom ≫ p.hom = 𝟙 _ := congrArg Action.Hom.hom t
  have e : operator X g ≫ i.hom = i.hom ≫ operator Y g := i.comm g
  unfold fixedBy at *
  rw [← comp_id (operator X g),← m,← assoc,e,h,comp_id]

omit [IsAlgClosed k] in
theorem fixedBy.of_constituents {g : G} {X : D}
    (h : ∀ (i : SimpleClass D) (f : i.rep ⟶ X), f ≠ 0 → fixedBy g i.rep) : fixedBy g X := by
  apply Semisimple.map_ext_simple (F) (IsMultifusionCategory.semisimple (k := k) X)
  intro i f
  by_cases nz : f = 0
  · rw [nz,Functor.map_zero,zero_comp,zero_comp]
  have e : operator i.rep g ≫ f.hom = f.hom ≫ operator X g := f.comm g
  change f.hom ≫ operator X g = f.hom ≫ 𝟙 _
  rw [← e,h i f nz,id_comp,comp_id]

theorem fixedBy_isTensor (g : G) : IsTensorSubcategory (fixedBy (k := k) g) := by
  let := SimpleClass.fintype k D
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let S : ClosedSimpleClasses k D := ClosedSimpleClasses.ofTensorClosed k
    (fun i => fixedBy g i.rep)
    (fixedBy.of_simple (fusionUnitClassRepIso k).hom ((isIso_iff_nonzero _).mp inferInstance) rfl)
    (by
      intro i j l a b nz
      obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
      apply fixedBy.of_simple f hf
      change operator i.rep g ⊗ₘ operator j.rep g = 𝟙 _
      rw [a,b,id_tensorHom,whiskerLeft_id])
  have eq : fixedBy (k := k) g = S.property := by
    funext X
    apply propext
    exact ⟨fun a _ ⟨f,hf⟩ => fixedBy.of_simple f hf a,
      fun h => fixedBy.of_constituents fun i f hf => h i ⟨f,hf⟩⟩
  rw [eq]
  exact S.isTensor

theorem fixedBy_adjoint {P : ObjectProperty D} (g : G) :
    (∀ X : D, adjointSubcategory P X → fixedBy g X) ↔
      ∀ (X : D) [Simple X], P X → ∀ h : G, fixedBy ⁅g,h⁆ X := by
  constructor
  · intro a X _ h
    exact (simple_adjoint X g).mp (a _ fun _ _ _ incl => incl _ ⟨X,h,inferInstance,⟨Iso.refl _⟩⟩)
  · intro a X h
    have t := fixedBy_isTensor (k := k) g
    apply h _ t (t.serre k)
    rintro Y ⟨Z,hz,s,⟨e⟩⟩
    exact t.of_iso e.symm ((simple_adjoint Z g).mpr (a Z hz))

end CatLib.FiniteGroupRepresentations
