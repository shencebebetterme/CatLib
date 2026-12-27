/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:28:59 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductCriterion
public import CatLib.FusionCategory.Grading.CylinderComparison
public import CatLib.FusionCategory.Morita.BrauerPicardInterpolation

@[expose] public section

/-! # Interpolating marked equivalences by a cylinder

A product isomorphism gives a coherent diagram over the interval.
The vertical label at the single object is trivial, even when
the chosen comparison is nontrivial on the neutral component.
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

local notation "𝒥" => SingleObj Gᵐᵒᵖ
local notation "𝒟" => BrauerPicard.pentagon k B
local notation "f₀" => Prod.sectL 𝒥 (0 : Fin 2)
local notation "f₁" => Prod.sectL 𝒥 (1 : Fin 2)
local notation "π₁" => CategoryTheory.Prod.fst 𝒥 (Fin 2)

namespace FusionGrading.FixedExtension
variable (X Y : FixedExtension k G B)

/-- The actual cylinder has the two given diagrams as horizontal faces. -/
theorem exists_cylinder_of_equivalent (h : X.Equivalent Y) :
    ∃ y : (𝒟).Diagram (𝒥 × Fin 2),
      y.comap f₀ = X.diagram.val ∧ y.comap f₁ = Y.diagram.val ∧
        ∀ i, Nonempty (y.obj ((Prod.interval 𝒥).app i) ≅ 𝟙_ (BrauerPicard k B)) := by
  obtain ⟨j,hj⟩ := (X.equivalent_iff_productIso Y).mp h
  let a := X.2.associator
  let b := Y.2.associator
  obtain ⟨l,hl⟩ := b.exists_productIso_of_classOf_eq b rfl
  let x (i : Fin 2) := if i = 0 then a.diagram.toDiagramFrame else b.diagram.toDiagramFrame
  let z (i : Fin 2) : BrauerPicard.Comparison (x i) b.diagram := by
    by_cases hi : i = 0
    · rw [show x i = a.diagram.toDiagramFrame from ite_eq_left hi]
      exact j.diagramComparison a b
    · rw [show x i = b.diagram.toDiagramFrame from ite_eq_right hi]
      exact l.diagramComparison b b
  refine ⟨(BrauerPicard.Comparison.joined z).pull, ?_, ?_, ?_⟩

  · rw [BrauerPicard.Comparison.joined_pull]
    exact j.pull_eq_of_intertwines a b hj
  · rw [BrauerPicard.Comparison.joined_pull]
    exact l.pull_eq_of_intertwines b b hl
  · intro i
    exact ⟨a.diagram.identityIso i⟩

/-- A purely simplicial criterion for equivalence, allowing an arbitrary
trivialization on the base vertex. -/
theorem equivalent_iff_cylinder [Finite G] :
    X.Equivalent Y ↔ ∃ y : (𝒟).Diagram (𝒥 × Fin 2),
      y.comap f₀ = X.diagram.val ∧ y.comap f₁ = Y.diagram.val ∧
        Nonempty (y.obj ((Prod.interval 𝒥).app (SingleObj.star _)) ≅
          𝟙_ (BrauerPicard k B)) := by
  constructor
  · intro h
    obtain ⟨y,h₀,h₁,v⟩ := X.exists_cylinder_of_equivalent Y h
    exact ⟨y,h₀,h₁,v _⟩
  · rintro ⟨y,h₀,h₁,⟨v⟩⟩
    exact X.equivalent_of_cylinder Y h₀ h₁ (fun i => by cases i; exact v)
end FusionGrading.FixedExtension
end CatLib
