/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:09:37 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.RelativeCenterCriterion
public import CatLib.FusionCategory.SuperWitt.ProductExistence
public import CatLib.FusionCategory.Witt.Uniqueness

/-! # Uniqueness of the completely anisotropic super-Witt representative

A product over super vector spaces loses a factor of two in dimension.
Passing to a minimal extension restores precisely this factor. If the two
classes agree, choose a minimal extension of the folded product which is
a Drinfeld center. The two forgetful composites are equivalences by the
same dimension argument as for the ordinary Witt group.

See Davydov, Nikshych and Ostrik, *On the structure of the Witt group
of braided fusion categories*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X Y Z : Model k}

/-- Comparison of two anisotropic factors of a folded product over
super vector spaces, via a minimal central extension. -/
def Product.anisotropicEquivalence (p : Product X Y.reverse Z)
    {U : Witt.Model k} (j : LinearBraidedEmbedding k Z.C U.C)
    (hj : IsMinimalExtension Z U j)
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    (e : LinearBraidedEquivalence k U.C (Center B))
    (hx : IsCompletelyAnisotropic k X.C) (hy : IsCompletelyAnisotropic k Y.C) :
    LinearBraidedEquivalence k X.C Y.C := by
  let := SimpleClass.fintype k Z.C
  let := FusionCategory.center k B
  let J : Z.C ⥤ Center B := j.F ⋙ e.equiv.functor
  let F : X.C ⥤ Center B := p.left.F ⋙ J
  let G : Y.reverse.C ⥤ Center B := p.right.F ⋙ J
  have dim : fusionGlobalFPDim (C := X.C) k * fusionGlobalFPDim (C := Y.reverse.C) k =
      fusionGlobalFPDim (C := B) k ^ 2 := by
    rw [p.fpDim, mul_comm, (isMinimalExtension_iff j).mp hj,
      fusionGlobalFPDim_equivalence k e.equiv, globalFPDim_center]
  have hr : IsCompletelyAnisotropic k Y.reverse.C := hy.reverse
  obtain ⟨hf,hg⟩ := FusionCenter.anisotropicFactorEquivalences
    (X := X.C) (Y := Y.reverse.C) (B := B) F G hx hr dim
  exact equivalenceOfCentralizingLifts F G k (fun V W => (p.centralizes V W).map J)

/-- Completely anisotropic representatives of the same super-Witt class
are linearly braided equivalent. -/
theorem anisotropic_unique (q : classOf X = classOf Y)
    (hx : IsCompletelyAnisotropic k X.C) (hy : IsCompletelyAnisotropic k Y.C) :
    Nonempty (LinearBraidedEquivalence k X.C Y.C) := by
  obtain ⟨Z,⟨p⟩⟩ := exists_product X Y.reverse
  have z : classOf Z = 0 := by
    rw [← p.add, reverse_class, q, add_neg_cancel]
  obtain ⟨U,j,hj,B,c,t,⟨e⟩⟩ := (class_eq_zero_iff_centerExtension Z).mp z
  exact ⟨p.anisotropicEquivalence j hj e hx hy⟩

theorem class_eq_iff_braided (hx : IsCompletelyAnisotropic k X.C)
    (hy : IsCompletelyAnisotropic k Y.C) :
    classOf X = classOf Y ↔ TensorCategory.IsBraidedEquivalent k X.C Y.C := by
  rw [TensorCategory.isBraidedEquivalent_iff_nonempty]
  exact ⟨fun q => anisotropic_unique q hx hy, fun e => of_equivalence e.some⟩

end CatLib.SuperWitt
