/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:38:27 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductCylinder
public import CatLib.AlgebraicTopology.CategoricalGroup.RelatedComap
public import CatLib.AlgebraicTopology.CategoricalGroup.Representatives
public import CatLib.FusionCategory.Morita.BrauerPicardSpace
public import CatLib.AlgebraicTopology.ClassifyingSpace

@[expose] public section

/-!
# Marked extensions and diagrams of the Brauer–Picard group

The single-object category composes group elements in categorical
order. Inversion matches this convention to the multiplication of
degrees. A based diagram has the regular neutral component, so every
class contains a diagram of actual products.
-/

noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BrauerPicard CategoricalGroup
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
  {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

open Opposite Simplicial
open CategoricalGroup.Pentagon
namespace FusionGrading
variable {H : Type (u+2)} [Group H] (e : H ≃* G)
local notation "𝒟" => BrauerPicard.pentagon k B
local notation "𝒥" => SingleObj H
local notation "j₀" => SingleObj.star H
local notation "bp" => BrauerPicard.vertex k B
local notation "rev" => e.trans (MulEquiv.inv' G)

namespace FixedExtension
variable (X Y : FixedExtension k G B)

/-- Actual pairings of the homogeneous components as a diagram over the
chosen model of the group. -/
def classifyingDiagram : (𝒟).Diagram 𝒥 :=
  X.diagram.val.reindex (rev)

/-- Every diagram based at the regular vertex reads back to actual
extension data, including the reassociators. -/
theorem exists_classifyingDiagram {x : (𝒟).Diagram 𝒥}
    (h : x.toMap.app (op ⦋0⦌) (ComposableArrows.mk₀ j₀) = bp) :
    ∃ X : FixedExtension k G B, X.classifyingDiagram e = x := by
  have r : x.obj (𝟙 j₀) = regular k B :=
    congrArg (fun v : (𝒟).Simplex (Fin 1) => v.edge 0 0 le_rfl) h
  let d : RegularDiagram k G B := ⟨x.reindex (rev).symm,
    (x.reindex_identity (rev).symm).trans r⟩
  refine ⟨d.extension,?_⟩
  rw [classifyingDiagram, diagram_extension]
  exact x.reindex_symm_apply (rev)

variable [Finite G]

theorem equivalent_iff_related :
    X.Equivalent Y ↔ Diagram.Related j₀ (X.classifyingDiagram e) (Y.classifyingDiagram e) := by
  rw [classifyingDiagram, classifyingDiagram, Diagram.related_reindex_iff]
  exact equivalent_iff_cylinder X Y

variable (k B) in
/-- Every class is reached. The cylinder criterion proves injectivity
before passage to topological realization. -/
def diagramClasses : Classes k G B ≃ Diagram.Classes (𝒟) j₀ := by
  let f : Classes k G B → Diagram.Classes (𝒟) j₀ :=
    Quotient.lift (fun X => Diagram.classOf j₀ (X.classifyingDiagram e))
      (fun X Y h => (Diagram.classOf_eq_iff j₀ _ _).mpr ((X.equivalent_iff_related e Y).mp h))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    exact Quotient.inductionOn₂ x y fun X Y h =>
      Quotient.sound ((X.equivalent_iff_related e Y).mpr ((Diagram.classOf_eq_iff j₀ _ _).mp h))
  · intro t
    obtain ⟨x,rfl⟩ := Diagram.classOf_surjective j₀ t
    obtain ⟨y,hy,h⟩ := Diagram.exists_related j₀ x bp
    obtain ⟨X,rfl⟩ := exists_classifyingDiagram e hy
    exact ⟨Quotient.mk _ X,(Diagram.classOf_eq_iff _ _ _).mpr h.symm⟩

@[simp] theorem diagramClasses_mk :
    diagramClasses (e := e) k B (Quotient.mk _ X) =
      Diagram.classOf j₀ (X.classifyingDiagram e) := rfl

end FixedExtension
end FusionGrading
end CatLib
