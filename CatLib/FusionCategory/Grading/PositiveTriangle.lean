/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:09:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargePresentation
public import CatLib.FusionCategory.Morita.PicardNerve

@[expose] public section

/-!
# Positive triangles on charged components

Comparing with the standard relative product on the left modules gives
a bimodule equivalence of outputs. The equation on pure tensors forces
that comparison to preserve the charge. Inverting the lift gives a
positive pairing on the prescribed output module.
-/

noncomputable section

namespace CatLib.PicardMultiplication.NeutralCharge.Positive
open CategoryTheory MonoidalCategory PicardModule CategoricalGroup
open scoped CategoryTheory.Prod Classical
attribute [local instance] positiveMonoidal toBrauerPicardMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

open BrauerPicard (ofProduct)
open Functor.LaxMonoidal
variable {G : Type u} [Group G] {P : PicardMultiplication k G C}
  {b : P.NeutralCharge} (hb : b.Positive)
local notation "S" a:max => picard b hb a
local notation "J" a:max => equivalence hb a
local notation "F" => toBrauerPicard k C

theorem exists_positive_triangle {g h l : G} (w : g*h = l) :
    ∃ T : Pairing (S g) (S h) (S l),
      (P.productTo w).IsProductMap T.val (J g) (J h) (J l) := by
  subst l
  let V := positiveProduct.{u,u+1} (S g) (S h)
  obtain ⟨K,p⟩ := hb.exists_comparison g h V
  have e : (hb.presentation (g*h)).Lifts ((S g).product (S h)).presentation
      (BrauerPicard.ofEquivalence (M := P.component (g*h))
        (N := ((S g).product (S h)).positiveBimodule) K) :=
    (hb.lifts_iff _ K).mpr
      (hb.through_output g h K p (positiveProduct_isModuleProduct.{u,u+1} _ _))
  obtain ⟨a,ha⟩ := e
  change BrauerPicard.ofEquivalence (M := P.component (g*h))
      (N := ((S g).product (S h)).positiveBimodule) K ≫ 𝟙 _ =
    (hb.presentation (g*h)).identify ≫ (F).map a at ha
  rw [Category.comp_id] at ha
  obtain ⟨U,hU,hu⟩ := IsModuleProduct.toHom_surjective
    (M := S g) (N := S h) (L := S (g*h)) (inv a)
  refine ⟨⟨U,hU⟩, (BrauerPicard.isProductMap_iff
    (M := P.component g) (N := P.component h) (P := P.component (g*h))
    (M' := (S g).positiveBimodule) (N' := (S h).positiveBimodule)
    (P' := (S (g*h)).positiveBimodule) (P.product g h) U (J g) (J h) (J (g*h))).mpr ?_⟩
  have q := (BrauerPicard.isProductMap_iff
    (M := P.component g) (N := P.component h) (P := P.component (g*h))
    (M' := (S g).positiveBimodule) (N' := (S h).positiveBimodule)
    (P' := ((S g).product (S h)).positiveBimodule) (P.product g h) V (J g) (J h) K).mp p
  rw [ha,← Category.assoc] at q
  rw [← hU.map_toHom,hu,Functor.map_inv,← Category.assoc,IsIso.eq_comp_inv]
  exact q

end CatLib.PicardMultiplication.NeutralCharge.Positive
