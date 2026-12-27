/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:10:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DiagramExtension
public import CatLib.AlgebraicTopology.CategoricalGroup.Difference

@[expose] public section

/-! # Scalar differences on a cylinder of graded products

The two ends of a diagram on a fixed frame have the same class,
because the prism relates the cocycles by a coboundary.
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

open BrauerPicard.RegularDiagram
namespace PicardMultiplication.CoherentReassociation
universe t r
variable {I : Type t} [Category.{r} I] {P : PicardMultiplication k G B}
    {x y : (BrauerPicard.pentagon k B).Diagram I}
    {z : CategoryThreeCocycle I kˣ}
    (a b : P.CoherentReassociation)
local notation "𝒥" => SingleObj Gᵐᵒᵖ

/-- The scalar cocycle of the tetrahedra agrees with the twist of the
balanced reassociators. -/
theorem twist_restrict (h : x.Differs y.toDiagramData z.app)
    (F : 𝒥 ⥤ I) (hx : x.comap F = a.diagram) (hy : y.comap F = b.diagram) :
    b = a.twist (z.isCocycle F) := by
  have m : a.diagram.Differs b.diagram.toDiagramData (fun {_ _ _ _} f g l =>
      z.app (F.map f) (F.map g) (F.map l)) := by
    rw [← hx, ← hy]
    intro i j l k f g u fg gu t p q r s
    exact h _ _ _ _
  apply Subtype.ext
  funext i j l
  apply Iso.ext
  ext X
  let p := edge_mul (rfl : i*j = _)
  let q := edge_mul (rfl : j*l = _)
  let r := edge_mul (mul_assoc i j l)
  let s := edge_mul (rfl : i*(j*l) = _)
  have e := eq_of_heq (m p q r s)
  have d := congrArg (fun t => t.val.hom.app X) e
  change (b.property.1.reindex (rfl : i*j = _) (rfl : j*l = _) (mul_assoc i j l) rfl).choose.hom.app X =
    z.restrict F i j l • (a.property.1.reindex (rfl : i*j = _) (rfl : j*l = _)
      (mul_assoc i j l) rfl).choose.hom.app X at d
  rw [b.property.1.reindex_standard,a.property.1.reindex_standard] at d
  rw [twist_app]
  exact d

theorem classOf_eq_of_prism (c : P.CoherentReassociation)
    (h : x.Differs y.toDiagramData z.app)
    {F H : SingleObj Gᵐᵒᵖ ⥤ I} (η : F ⟶ H)
    (hf : x.comap F = a.diagram) (hh : x.comap H = a.diagram)
    (hb : y.comap F = b.diagram) (hc : y.comap H = c.diagram) :
    classOf b = classOf c := by
  have w := ((z.isCocycle H).cohomologyClass_eq_iff (z.isCocycle F)).mpr ⟨_,z.gauge η⟩
  apply a.classification.injective
  rw [twist_restrict a b h F hf hb,twist_restrict a c h H hh hc,
    classification_twist, classification_twist, w]

end PicardMultiplication.CoherentReassociation
end CatLib
