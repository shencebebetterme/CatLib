/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:49:03 +08:00
-/
module

public import CatLib.Classification.Pointed.DihedralAction
public import CatLib.FusionCategory.Pointed.Braided.EquivariantRibbon
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
import CatLib.FusionCategory.SmallGlobal.Dihedral

/-! # The underlying tensor category of dihedral equivariantizations

An induced object on a free orbit is simple of the order of the acting
group. For an involution and an odd prime number of degrees the resulting
nonpointed category is tensor equivalent to the dihedral representation
category.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding.IsometricAction
open CategoryTheory GeneralizedDihedral AbelianThreeCocycle TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

variable {H : Type} [CommGroup H] [Fintype H] {v : cocycles H ℂˣ}

theorem not_pointed_of_free {G : Type*} [Group G] [Fintype G] (K : IsometricAction G v)
    (a : H) (free : ∀ g, K.onDegrees g a = a → g = 1) (size : Fintype.card G ≠ 1) :
    ¬ IsPointedTensorCategory (C := K.Model) := by
  intro pt
  let := K.simple_induced a free
  have h := fusionFPDim_rep_of_invertible ℂ (SimpleClass.of (K.induced a)) (pt _ inferInstance)
  rw [fusionFPDim_iso ℂ (SimpleClass.repOfIso _),K.induced_dimension] at h
  exact size (by exact_mod_cast h)

theorem dihedral_tensor (K : IsometricAction Two v)
    {q : ℕ} [NeZero q] (prime : q.Prime) (large : 2 < q)
    (card : Nat.card H = q) (np : ¬ IsPointedTensorCategory (C := K.Model)) :
    IsTensorEquivalent ℂ K.Model (FDRep ℂ (DihedralGroup q)) := by
  let := SimpleClass.fintype ℂ K.Model
  have d : fusionGlobalFPDim (C := K.Model) ℂ = ((2*q : ℕ) : ℝ) := by
    rw [K.model_dimension,card,show Fintype.card Two = 2 by decide]
    norm_num
  obtain ⟨E,l,a,⟨m⟩⟩ := SmallGlobal.dihedral prime large d np
  exact (isTensorEquivalent_iff ..).mpr ⟨E,m,a,l⟩

end CatLib.PointedBraiding.IsometricAction
