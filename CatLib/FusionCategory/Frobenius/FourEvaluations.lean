/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:48:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourCrossings

/-! # Cabling the five profinite words on four factors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

namespace Four
variable (s : System C κ) (t : Lift X κ) (f : FreePair)

omit [BraidedCategory C] in
theorem map_continuous (F : C ⥤ C) [F.Additive] [F.Linear ℂ] {g : FreePair →* End X}
    (c : PlaceContinuous κ.toRingHom g) :
    PlaceContinuous κ.toRingHom ((F.mapEnd X).comp g) :=
  ((c.map End.linearEquiv.toLinearMap).map (F.mapLinearMap ℂ)).map
    End.linearEquiv.symm.toLinearMap

namespace Lift

theorem left_hom : (t.op u).asHom = ((β_ X X).hom ▷ X) ▷ X := by rw [t.left]; rfl

theorem middle_hom : (t.op v).asHom = (lastCrossing X X).hom ▷ X := by rw [t.middle]; rfl

theorem right_hom : (t.op w).asHom = (lastCrossing X (X ⊗ X)).hom := by rw [t.right]; rfl

theorem transport {g : FreePair →* End Y} (c : PlaceContinuous κ.toRingHom g) (x y : pro)
    (e : chain X ⟶ Y)
    (i : (t.op x).asHom ≫ e = e ≫ (g first).asHom)
    (j : (t.op y).asHom ≫ e = e ≫ (g second).asHom) :
    (t.op (evaluate x y f)).asHom ≫ e = e ≫ (g f).asHom := by
  let h := t.op.comp (evaluate x y).toMonoidHom
  have d : PlaceContinuous κ.toRingHom h := t.cont.comp (evaluate x y).continuous
  refine profinite_intertwines d c e ?_ ?_ f
  · change (t.op (evaluate _ _ first)).asHom ≫ _ = _
    rwa [evaluate_first]
  change (t.op (evaluate _ _ second)).asHom ≫ _ = _
  rwa [evaluate_second]

theorem same {g : FreePair →* End (chain X)} (c : PlaceContinuous κ.toRingHom g) (x y : pro)
    (i : (t.op x).asHom = (g first).asHom) (j : (t.op y).asHom = (g second).asHom) :
    (t.op (evaluate x y f)).asHom = (g f).asHom := by
  simpa only [Category.id_comp,Category.comp_id] using t.transport f c x y (𝟙 _)
    (by rw [Category.id_comp,Category.comp_id,i]) (by rw [Category.id_comp,Category.comp_id,j])

theorem one :
    (t.op (evaluate (u^2) (v^2) f)).asHom = (s.op X X X f).asHom ▷ X := by
  refine t.same f (map_continuous (tensorRight X) (s.cont X X X)) _ _ ?_ ?_
  · change _ = (s.op X X X first).asHom ▷ X
    rw [s.x]
    simp only [sq,map_mul,End.mul_asHom,left_hom,turn,Iso.trans_hom]
    monoidal
  · change _ = (s.op X X X second).asHom ▷ X
    rw [s.y]
    simp only [sq,map_mul,End.mul_asHom,middle_hom,turn,Iso.trans_hom,
      lastCrossing,whiskerLeftIso_hom,Iso.symm_hom]
    monoidal

theorem two :
    (t.op (evaluate (u*v^2*u) (w*v^2*w) f)).asHom ≫ (α_ X X X).hom ▷ X =
      (α_ X X X).hom ▷ X ≫ (s.op X (X ⊗ X) X f).asHom := by
  refine t.transport f (s.cont _ _ _) _ _ _ ?_ ?_
  · rw [s.x]
    simp only [sq,map_mul,End.mul_asHom,left_hom,middle_hom,turn,Iso.trans_hom,
      lastCrossing,whiskerLeftIso_hom,Iso.symm_hom,
      braiding_tensor_left_hom,braiding_tensor_right_hom]
    monoidal
  · rw [s.y]
    simp only [sq,map_mul,End.mul_asHom,middle_hom,right_hom,turn,Iso.trans_hom,
      lastCrossing,whiskerLeftIso_hom,Iso.symm_hom,
      braiding_tensor_left_hom,braiding_tensor_right_hom]
    monoidal

theorem three :
    (t.op (evaluate (v^2) (w^2) f)).asHom ≫ (α_ X X X).hom ▷ X ≫ (α_ X (X ⊗ X) X).hom =
      ((α_ X X X).hom ▷ X ≫ (α_ X (X ⊗ X) X).hom) ≫ X ◁ (s.op X X X f).asHom := by
  refine t.transport f (map_continuous (tensorLeft X) (s.cont X X X)) _ _ _ ?_ ?_
  · change _ = _ ≫ X ◁ (s.op X X X first).asHom
    rw [s.x]
    simp only [sq,map_mul,End.mul_asHom,middle_hom,turn,Iso.trans_hom,
      lastCrossing,whiskerLeftIso_hom,Iso.symm_hom]
    monoidal
  · change _ = _ ≫ X ◁ (s.op X X X second).asHom
    rw [s.y]
    simp only [sq,map_mul,End.mul_asHom,right_hom,turn,Iso.trans_hom,
      lastCrossing,whiskerLeftIso_hom,Iso.symm_hom]
    monoidal

theorem four :
    (t.op (evaluate (v*u^2*v) (w^2) f)).asHom = (s.op (X ⊗ X) X X f).asHom := by
  refine t.same f (s.cont (X ⊗ X) X X) _ _ ?_ ?_
  · rw [s.x]
    simp only [sq,map_mul,End.mul_asHom,middle_hom,left_hom,turn,Iso.trans_hom,
      lastCrossing,whiskerLeftIso_hom,Iso.symm_hom,
      braiding_tensor_left_hom,braiding_tensor_right_hom]
    monoidal
  · rw [s.y]
    simp only [sq,map_mul,End.mul_asHom,right_hom,turn,Iso.trans_hom,
      lastCrossing,whiskerLeftIso_hom,Iso.symm_hom]
    monoidal

theorem five :
    (t.op (evaluate (u^2) (v*w^2*v) f)).asHom ≫ (α_ (X ⊗ X) X X).hom =
      (α_ (X ⊗ X) X X).hom ≫ (s.op X X (X ⊗ X) f).asHom := by
  refine t.transport f (s.cont _ _ _) _ _ _ ?_ ?_
  · rw [s.x]
    simp only [sq,map_mul,End.mul_asHom,left_hom,turn,Iso.trans_hom]
    monoidal
  · rw [s.y]
    simp only [sq,map_mul,End.mul_asHom,middle_hom,right_hom,turn,Iso.trans_hom,
      lastCrossing,whiskerLeftIso_hom,Iso.symm_hom,
      braiding_tensor_left_hom,braiding_tensor_right_hom]
    monoidal

end Lift

end Four

end Cable


end CatLib.Frobenius.Growth
