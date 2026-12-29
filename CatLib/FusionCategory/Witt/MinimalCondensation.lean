/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:21:41 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.LagrangianCriterion
public import CatLib.FusionCategory.Witt.CondensationCriterion
public import CatLib.FusionCategory.Witt.MinimalDimension

/-! # Minimal representatives without a universe restriction

A maximal connected étale algebra gives a representative of minimum
global Frobenius–Perron dimension. All such algebras in a fixed ambient
category have the same dimension, and they are Lagrangian precisely
when that ambient category is Witt trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.NondegenerateBraidedFusion
open CategoryTheory MonoidalCategory CondensableAlgebraClass
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (X Y : NondegenerateBraidedFusion k)

theorem wittClass_eq_zero_iff_rank_one (a : IsCompletelyAnisotropic k X.C) :
    X.wittClass = 0 ↔ Nat.card (SimpleClass X.C) = 1 := by
  obtain ⟨M,⟨E⟩⟩ := X.exists_wittModel
  rw [X.wittClass_eq (M := M) E,
    Witt.class_eq_zero_of_anisotropic_iff (X := M) (E.completelyAnisotropic_iff.mpr a),
    fusionGlobalFPDim_eq_one_iff_rank_one, Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv)]

theorem minimal_dimension (a : IsCompletelyAnisotropic k X.C) (e : X.wittClass = Y.wittClass) :
    fusionGlobalFPDim (C := X.C) k ≤ fusionGlobalFPDim (C := Y.C) k := by
  obtain ⟨M,⟨E⟩⟩ := X.exists_wittModel
  obtain ⟨N,⟨F⟩⟩ := Y.exists_wittModel
  rw [X.wittClass_eq (M := M) E,Y.wittClass_eq (M := N) F] at e
  rw [← fusionGlobalFPDim_equivalence k E.equiv,← fusionGlobalFPDim_equivalence k F.equiv]
  exact (Witt.anisotropic_iff_minimal_dimension M).mp (E.completelyAnisotropic_iff.mpr a) N e

variable {A : X.C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

theorem localModel_minimal (m : IsMax (of h)) (e : X.wittClass = Y.wittClass) :
    fusionGlobalFPDim (C := (X.localModel h).C) k ≤ fusionGlobalFPDim (C := Y.C) k :=
  (X.localModel h).minimal_dimension Y (X.localModel_anisotropic h m)
    ((X.wittClass_localModel h).trans e)

/-- A maximum of the dimension function, even though the algebra class
itself need not be a greatest element of the embedding order. -/
theorem isMax_iff_largest_dimension :
    IsMax (of h) ↔ ∀ (B : X.C) [MonObj B], IsConnectedEtaleAlgebraObject k B →
      fusionFPDim k B ≤ fusionFPDim k A := by
  constructor
  · intro m B b g
    have le := X.localModel_minimal (X.localModel g) h m (X.wittClass_localModel g).symm
    let := LocalModules.braidedFusion k A h
    let := (LocalModules.braidedFusion k A h).rigid
    let := LocalModules.braidedFusion k B g
    let := (LocalModules.braidedFusion k B g).rigid
    change fusionGlobalFPDim (C := LocalModules A) k ≤ fusionGlobalFPDim (C := LocalModules B) k at le
    have pos : 0 < fusionGlobalFPDim (C := X.C) k :=
      lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k X.C)
    have pa := LocalModules.fpDim_pos_of_connectedEtale k h
    have pb := LocalModules.fpDim_pos_of_connectedEtale k g
    rw [LocalModules.globalFPDim k A h X.nd, LocalModules.globalFPDim k B g X.nd,
      div_le_div_iff₀ (sq_pos_of_pos pa) (sq_pos_of_pos pb)] at le
    exact (sq_le_sq₀ pb.le pa.le).mp (le_of_mul_le_mul_left le pos)
  · intro bound b
    refine Quotient.inductionOn b ?_
    intro W le
    by_contra not_le
    exact (strictMono_fpDim (lt_of_le_not_ge le not_le)).not_ge (bound W.obj.X W.property)

theorem wittClass_eq_zero_iff_lagrangian (m : IsMax (of h)) :
    X.wittClass = 0 ↔ IsLagrangianAlgebra k A := by
  rw [← X.wittClass_localModel h,
    (X.localModel h).wittClass_eq_zero_iff_rank_one (X.localModel_anisotropic h m)]
  exact (isLagrangianAlgebra_iff_local_rank_one k A h X.nd).symm

end CatLib.NondegenerateBraidedFusion
