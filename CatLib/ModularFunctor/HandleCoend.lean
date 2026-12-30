/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:37:07 +08:00
-/
module

public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.TensorCategory.Center.CanonicalAlgebra.Coend
public import CatLib.TensorCategory.Center.CoendPairing
public import CatLib.TensorCategory.Center.Regular

/-! # The semisimple handle represents the right dual coend

Use the canonical algebra's dinatural maps for the tensor functor.
Passing to the chosen dual representatives changes the order of the
two strands and the indexing of the finite biproduct.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

open CategoryTheory MonoidalCategory Limits TensorCategory TensorCategory.CanonicalAlgebra
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]

local notation "L" => SimpleClass C
local notation "A" => (fun i : SimpleClass C => ((SimpleClass.rep i)ᘁ : C))
local notation "P" => (fun i : SimpleClass C => ((SimpleClass.rep i)ᘁ : C) ⊗ (SimpleClass.rep i))
local notation "F" => (⨁ (P))
local notation "hC" => isSplitSemisimple_out k (AdmitsFusion.ofExisting k C)
local notation "hE" => LinearTensorProduct.IsBilinear.tensor (C := C) (k := k)
local notation "H" => handleObject (C := C) k

/-- The unbraided presentation of the seam, with the dual leg first. -/
def seamLeg (X : C) : (Xᘁ : C) ⊗ X ⟶ F :=
  iota (tensor C) (A) (hC) X (Xᘁ : C)

theorem seamLeg_simple (i : L) :
    seamLeg k i.rep = biproduct.ι (P) i :=
  iota_family (A) (hE) (hC) i

/-- The simple-summand inclusions suffice to establish universality
with respect to all objects, including nonsimple boundary labels. -/
theorem seamCoend : IsRightDualCoend (F) (seamLeg k) := by
  constructor
  · intro X Y f
    have h := iota_dinatural (A) (hE) (hC) X (Xᘁ : C) Y (Yᘁ : C) f
    change ((fᘁ) ⊗ₘ 𝟙 X) ≫ seamLeg k X = (𝟙 (Yᘁ : C) ⊗ₘ f) ≫ seamLeg k Y at h
    rwa [tensorHom_id, id_tensorHom] at h
  · intro Z g hg
    let d : F ⟶ Z := biproduct.desc (f := P) fun i => g i.rep
    have hd (i : L) : biproduct.ι (P) i ≫ d = g i.rep := biproduct.ι_desc _ _
    refine ⟨d, ?_, ?_⟩
    · intro X
      obtain ⟨D⟩ := (hC).decomp X
      unfold seamLeg
      erw [iota_eq_iotaOf (A) (hE) (hC) D, iotaOf, Preadditive.sum_comp]
      calc
        _ = ∑ j, (Xᘁ : C) ◁ D.π j ≫ (Xᘁ : C) ◁ D.ι j ≫ g X := by
          apply Finset.sum_congr rfl
          intro j _
          change (((D.ι j)ᘁ ⊗ₘ D.π j) ≫ biproduct.ι (P) (D.idx j)) ≫ d = _
          erw [Category.assoc, hd, tensorHom_def', Category.assoc, hg (D.ι j)]
        _ = _ := by
          simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
          rw [← Preadditive.sum_comp, ← whiskerLeft_sum, D.total, whiskerLeft_id, Category.id_comp]
    · intro z hz
      apply biproduct.hom_ext'
      intro i
      rw [hd, ← seamLeg_simple k i, hz]

variable [BraidedCategory C]

/-- The change from right-dual-first channels to the enumerated
simple and dual-representative pairs of the handle. -/
def seamIso : H ≅ F :=
  biproduct.whiskerEquiv (f := handleSummand k) (g := P)
    (Fintype.equivFin L).symm fun j =>
      let i := (Fintype.equivFin L).symm j
      letI := simple_rightDual k i.rep
      let e : (fusionDualClass k i).rep ≅ (i.repᘁ : C) := SimpleClass.repOfIso _
      (β_ (i.repᘁ : C) i.rep) ≪≫ whiskerLeftIso i.rep e.symm

/-- Insert an arbitrary label on the seam of the handle. -/
def handleLeg (X : C) : (Xᘁ : C) ⊗ X ⟶ H :=
  seamLeg k X ≫ (seamIso k).inv

theorem handleCoend : IsRightDualCoend (H) (handleLeg k) := by
  constructor
  · intro X Y f
    rw [handleLeg, handleLeg, ← Category.assoc, (seamCoend k).dinatural f, Category.assoc]
  · intro Z g hg
    obtain ⟨d, hd, hu⟩ := (seamCoend k (C := C)).universal g hg
    refine ⟨(seamIso k).hom ≫ d, fun X => ?_, fun z hz => ?_⟩
    · rw [handleLeg, Category.assoc, Iso.inv_hom_id_assoc, hd]
    · apply (cancel_epi (seamIso k).inv).mp
      rw [Iso.inv_hom_id_assoc]
      exact hu _ fun X => by rw [← Category.assoc]; exact hz X

end CatLib.ModularFunctor
