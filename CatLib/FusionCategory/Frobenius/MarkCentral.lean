/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:07:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkBlocks
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.UnitHalfBraiding

/-! # Half-braidings on arbitrary sums of marked objects -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory ℂ D] [FusionCategory ℂ E]
    {q : PivotalStructure D} {w : AbsoluteValue ℂ ℝ≥0}
attribute [local instance] FusionCategory.center centerRigid Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable {I : Type} {L : I → E} (c : ∀ i, HalfBraiding (L i))

theorem BlockFrame.half {A : E} (a : BlockFrame L A) :
    ∃ b : HalfBraiding A, ∀ i Y,
      a.ι i ▷ Y ≫ (b.β Y).hom = ((c (a.label i)).β Y).hom ≫ Y ◁ a.ι i := by
  let V (i : Fin a.size) : Center E := ⟨_,c (a.label i)⟩
  let e : (⨁ V).1 ≅ A := (Center.forget E).mapBiproduct V ≪≫ a.sumIso
  let u := TensorIdentityAut.transportCenterIso (⨁ V) e
  refine ⟨TensorIdentityAut.transportHalfBraiding (⨁ V).2 e,fun i Y => ?_⟩
  have hi : (biproduct.ι V i ≫ u.hom).f = a.ι i := by
    change (Center.forget E).map (biproduct.ι V i) ≫
      ((Center.forget E).mapBiproduct V).hom ≫ a.sumIso.hom = _
    have eq : biproduct.ι ((Center.forget E).obj ∘ V) i ≫
        ((Center.forget E).mapBiproduct V).inv = (Center.forget E).map (biproduct.ι V i) := by
      rw [Functor.mapBiproduct_inv,biproduct.ι_desc]
    rw [← eq,Category.assoc,Iso.inv_hom_id_assoc,BlockFrame.sumIso]
    exact biproduct.ι_desc _ _
  rw [← hi]
  exact (biproduct.ι V i ≫ u.hom).comm Y

namespace SourceMark
variable {F : D ⥤ E} [F.Monoidal] [F.Additive] {X Y : E} {n : SourceNorm q w}
    {z : ∀ i, SourceMark F (L i)} (hs : n.UnitSums) (hc : Covers n z)
    (hb : ∀ i j,
      Good n ((z i).tensor (z j)) ((z j).tensor (z i)) ((c i).β (L j)).hom ∧
      Good n ((z j).tensor (z i)) ((z i).tensor (z j)) ((c i).β (L j)).inv)
include hs hc hb

theorem cross_block (i : I) (y : SourceMark F Y) :
    Good n ((z i).tensor y) (y.tensor (z i)) ((c i).β Y).hom ∧
    Good n (y.tensor (z i)) ((z i).tensor y) ((c i).β Y).inv := by
  obtain ⟨a,hi,hp⟩ := hc y
  constructor
  · apply test_left z hs a hp
    intro j
    rw [(c i).naturality]
    exact (hb i _).1.thenGood ((hi j).right _)
  · apply test_right z hs a hp
    intro j
    rw [show a.ι j ▷ L i ≫ ((c i).β Y).inv =
        ((c i).β (L (a.label j))).inv ≫ L i ◁ a.ι j by
      apply (cancel_epi ((c i).β (L (a.label j))).hom).mp
      rw [← Category.assoc,← (c i).naturality,Category.assoc,Iso.hom_inv_id,Category.comp_id,
        Iso.hom_inv_id_assoc]]
    exact (hb i _).2.thenGood ((hi j).left _)

theorem central_of_blocks : Central n F := by
  intro X x
  obtain ⟨a,hi,hp⟩ := hc x
  obtain ⟨b,h⟩ := BlockFrame.half c a
  refine ⟨b,?_⟩
  intro Y y
  constructor
  · apply test_right z hs a hp
    intro i
    rw [h]
    exact (cross_block c hs hc hb _ y).1.thenGood ((hi i).left _)
  · apply test_left z hs a hp
    intro i
    rw [show Y ◁ a.ι i ≫ (b.β Y).inv =
        ((c (a.label i)).β Y).inv ≫ a.ι i ▷ Y by
      apply (cancel_epi ((c (a.label i)).β Y).hom).mp
      rw [← Category.assoc,← h,Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]]
    exact (cross_block c hs hc hb _ y).2.thenGood ((hi i).right _)

end SourceMark
end CatLib.Frobenius
