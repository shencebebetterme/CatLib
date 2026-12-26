/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:50:34 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TensorConstituents
public import CatLib.FusionCategory.ReverseTensor
public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings

/-! # Transport of a nilpotent tower to the reversed tensor product

Identify the simple labels of the reversed tensor category by taking
duals. This respects the order of tensor factors without requiring a
braiding or any choice of pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorConstituents
open CategoryTheory MonoidalCategory Limits MonoidalOpposite
attribute [local instance] Abelian.hasFiniteBiproducts FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

include k in
private theorem occurs_dual (X Y : C) [Simple X]
    (h : ∃ f : (Xᘁ : C) ⟶ (Yᘁ : C), f ≠ 0) : ∃ f : X ⟶ Y, f ≠ 0 := by
  let a := tensorRightHomLinearEquiv k (Xᘁ : C) Y (Yᘁ : C) (𝟙_ C)
  let b := tensorLeftHomLinearEquiv k Y X (Xᘁ : C) (𝟙_ C)
  let e := ((Linear.homCongr k (Iso.refl (Xᘁ : C)) (λ_ (Yᘁ : C)).symm).trans
    a.symm).trans (b.trans (Linear.homCongr k (Iso.refl Y) (ρ_ X)))
  rw [← Module.finrank_pos_iff_exists_ne_zero (R := k), simple_hom_finrank_swap k X Y,
    ← e.finrank_eq, Module.finrank_pos_iff_exists_ne_zero]
  exact h

variable (C) in
/-- Taking duals reverses the order in a based fusion ring. -/
def reverse : TensorConstituents k C Cᴹᵒᵖ where
  occurs i x := Nonempty (x.rep.unmop ≅ (i.repᘁ : C))
  unit := by
    let := RightRigidCategory.rightDual (𝟙_ C)
    exact ⟨(unmopEquiv C).functor.mapIso (fusionUnitClassRepIso k) ≪≫
      FusionCenter.unitRightDual.symm ≪≫ dualIso (fusionUnitClassRepIso k)⟩
  dual := by
    rintro i x ⟨e⟩
    let := simple_rightDual k i.rep
    let := simple_rightDual k x.rep
    let dx : (fusionDualClass k x).rep ≅ (x.repᘁ : Cᴹᵒᵖ) := SimpleClass.repOfIso _
    let di : (fusionDualClass k i).rep ≅ (i.repᘁ : C) := SimpleClass.repOfIso _
    exact ⟨(unmopEquiv C).functor.mapIso dx ≪≫ (semisimple_leftDual_iso_rightDual k
      (IsMultifusionCategory.semisimple (k := k)) x.rep.unmop).some ≪≫
      dualIso e.symm ≪≫ dualIso di⟩
  mul := by
    rintro i j x y z ⟨e⟩ ⟨d⟩ ⟨f,hf⟩
    let : Simple z.rep.unmop := simple_obj (unmopEquiv C).functor z.rep
    let := simple_rightDual k z.rep.unmop
    let l := SimpleClass.of (z.rep.unmopᘁ : C)
    let b : z.rep.unmop ≅ (l.repᘁ : C) :=
      (semisimple_iso_doubleDual k (IsMultifusionCategory.semisimple (k := k)) _).some ≪≫
        dualIso (SimpleClass.repOfIso _)
    let t := (d ⊗ᵢ e) ≪≫ (rightDualTensorIso i.rep j.rep).symm
    refine ⟨l, ⟨b⟩, occurs_dual k _ _ ⟨b.inv ≫ f.unmop ≫ t.hom, ?_⟩⟩
    have nz : (unmopEquiv C).functor.map f ≠ 0 := fun h => hf
      ((unmopEquiv C).functor.map_injective (h.trans (Functor.map_zero _ _ _).symm))
    intro h
    apply nz
    change f.unmop = 0
    simpa using congrArg (fun g => b.hom ≫ g ≫ t.inv) h
  from_unit := by
    rintro x ⟨e⟩
    let := RightRigidCategory.rightDual (𝟙_ C)
    let U := (unmopEquiv C).functor
    let a : U.obj x.rep ≅ U.obj (fusionUnitClass (C := Cᴹᵒᵖ) k).rep :=
      e ≪≫ dualIso (fusionUnitClassRepIso k).symm ≪≫ FusionCenter.unitRightDual ≪≫
        U.mapIso (fusionUnitClassRepIso k).symm
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨U.preimageIso a⟩

theorem reverse_surjective (x : SimpleClass Cᴹᵒᵖ) : ∃ i, (reverse k C).occurs i x := by
  let : Simple x.rep.unmop := simple_obj (unmopEquiv C).functor x.rep
  let := simple_rightDual k x.rep.unmop
  refine ⟨SimpleClass.of (x.rep.unmopᘁ : C), ⟨?_⟩⟩
  exact (semisimple_iso_doubleDual k (IsMultifusionCategory.semisimple (k := k)) _).some ≪≫
    dualIso (SimpleClass.repOfIso _)

include k in
theorem nilpotent_reverse (nil : IsNilpotentFusion C) :
    IsNilpotentFusion Cᴹᵒᵖ :=
  (reverse k C).nilpotent (reverse_surjective k) nil

end CatLib.TensorConstituents
