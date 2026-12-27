/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:19:59 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedCylinder
public import CatLib.FusionCategory.Grading.ChargedNormalization
public import CatLib.AlgebraicTopology.CategoricalGroup.Classes
public import CatLib.AlgebraicTopology.CategoricalGroup.RelatedComap

@[expose] public section

/-!
# Algebraic representatives of pointed Picard diagrams

Invert the edge label to pass between categorical composition and
multiplication of degrees. No nondegeneracy is used in the cylinder test.
-/

noncomputable section

namespace CatLib.FusionGrading.ChargedExtension
open CategoryTheory MonoidalCategory CategoricalGroup
open PicardModule
open scoped CategoryTheory.Prod Classical
attribute [local instance] positiveMonoidal toBrauerPicardMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
open PicardMultiplication BrauerPicard.RegularDiagram
open CategoricalGroup.Pentagon
variable {G : Type u} [Group G]
local notation "𝒟" => PicardModule.pentagon k C
local notation "ℬ" => BrauerPicard.pentagon k C
variable {H : Type (u+2)} [Group H] (e : H ≃* G)
local notation "𝒥" => SingleObj H
local notation "j₀" => SingleObj.star H
local notation "rev" => e.trans (MulEquiv.inv' G)

def classifyingDiagram (X : ChargedExtension k G C) : (𝒟).Diagram 𝒥 :=
  X.diagram.reindex (rev)

theorem equivalent_iff_related (X Y : ChargedExtension k G C) :
    X.Equivalent Y ↔ Diagram.Related j₀ (X.classifyingDiagram e) (Y.classifyingDiagram e) := by
  rw [classifyingDiagram,classifyingDiagram,Diagram.related_reindex_iff]
  exact X.presents_diagram.equivalent_iff_related Y.presents_diagram

theorem exists_related (x : (𝒟).Diagram 𝒥) :
    ∃ X : ChargedExtension k G C, Diagram.Related j₀ (X.classifyingDiagram e) x := by
  obtain ⟨X,h⟩ := exists_presenting (x.reindex (rev).symm)
  have r := (Diagram.related_reindex_iff (rev)).mpr
    (X.presents_diagram.related h (Equivalent.refl X))
  rw [Diagram.reindex_symm_apply] at r
  exact ⟨X,r⟩

variable (k C) in
/-- Quotient classification before geometric realization. -/
def diagramClasses : Classes k G C ≃ Diagram.Classes (𝒟) j₀ :=
  Diagram.classesEquiv j₀ (equivalence k G C) (fun X => X.classifyingDiagram e)
    (fun X Y => X.equivalent_iff_related e Y) (exists_related e)

@[simp] theorem diagramClasses_mk (X : ChargedExtension k G C) :
    diagramClasses k C e X.classOf = Diagram.classOf j₀ (X.classifyingDiagram e) := rfl

end CatLib.FusionGrading.ChargedExtension
