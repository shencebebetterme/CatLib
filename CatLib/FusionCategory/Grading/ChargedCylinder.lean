/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:17:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedPullback
public import CatLib.FusionCategory.Grading.ChargedInterpolation
public import CatLib.FusionCategory.Grading.DiagramTwist
public import CatLib.FusionCategory.Morita.PicardPrism
public import CatLib.AlgebraicTopology.CategoricalGroup.Vertical

@[expose] public section

/-!
# Charge-preserving comparisons from pointed homotopies

Transport along the cylinder gives a comparison on every edge lifting
through the Picard groupoid. Pulling back to the bottom frame reduces
the remaining difference to a scalar three-cocycle on the prism.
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
local notation "𝒥" => SingleObj Gᵐᵒᵖ
local notation "⋆" => SingleObj.star Gᵐᵒᵖ

local notation "f₀" => Prod.sectL 𝒥 (0 : Fin 2)
local notation "f₁" => Prod.sectL 𝒥 (1 : Fin 2)
local notation "π₁" => CategoryTheory.Prod.fst 𝒥 (Fin 2)
variable {X Y : ChargedExtension k G C}

theorem Presents.classOf_eq {x y : (𝒟).Diagram 𝒥}
    (u : X.Presents x) (v : Y.Presents y)
    (r : Diagram.Related ⋆ x y) : X.classOf = Y.classOf := by
  obtain ⟨w,rfl,rfl,⟨i⟩⟩ := r
  let V (a : 𝒥) : w.obj ((Prod.interval 𝒥).app a) ≅ 𝟙_ (PicardModule k C) := by
    cases a
    exact i
  obtain ⟨t,lt⟩ := compare_transport w (Prod.fromBottom 𝒥) (w.fromBottomIso V)
  obtain ⟨a,_,la⟩ := id u
  let z := (a.comap π₁).trans t
  obtain ⟨ω,h⟩ := Diagram.exists_difference
    (x := X.fixed.diagram.val.comap π₁) (y := z.pull) rfl
  obtain ⟨b,hb,eb⟩ := X.pull_class X u (z.comap f₀) (fun g =>
    (la g).comp (lt ((f₀).map (edge g))))
  obtain ⟨c,hc,ec⟩ := X.pull_class Y v (z.comap f₁) (fun g =>
    (la g).comp (lt ((f₁).map (edge g))))
  exact eb.symm.trans ((X.withAssociator_eq
    (CoherentReassociation.classOf_eq_of_prism X.fixed.2.associator b c
      (z := ω) h (Prod.interval 𝒥) rfl rfl hb hc)).trans ec)

theorem Presents.equivalent_iff_related {x y : (𝒟).Diagram 𝒥}
    (u : X.Presents x) (v : Y.Presents y) :
    X.Equivalent Y ↔ Diagram.Related ⋆ x y :=
  ⟨u.related v, fun w => (classOf_eq_iff X Y).mp (u.classOf_eq v w)⟩

end CatLib.FusionGrading.ChargedExtension
