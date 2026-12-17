/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:49:26 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DeligneLabels
public import CatLib.FusionCategory.Grading.WeakSubquotients
public import CatLib.FusionCategory.Deligne.CenterProduct
public import CatLib.FusionCategory.Witt.Comparison

/-! # Deligne products of weakly group-theoretical categories

Project the adjoint series to the first factor. After its nilpotence
class many steps the series lies in the second factor, whose own series
then terminates. For arbitrary Morita partners, apply the braided
factorization of the Drinfeld center of a Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {C D P R : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} P] [Category.{u} R]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k P] [FusionCategory k R]

/-- A product of nilpotent categories is nilpotent, with class bounded
by the sum of the classes of the factors. -/
theorem IsNilpotentFusion.deligne (k : Type u) [Field k] [IsAlgClosed k]
    {A B : Type (u+1)} [Category.{u} A] [Category.{u} B] [FusionCategory k A] [FusionCategory k B]
    (a : IsNilpotentFusion A) (b : IsNilpotentFusion B) :
    IsNilpotentFusion (FusionProduct k A B) := by
  obtain ⟨n,h⟩ := (leftLabels k A B).adjoint_tower_le a
  obtain ⟨m,t⟩ := (TensorConstituents.ofFunctor k (rightFactor k A B)).adjoint_tower b
  rw [leftLabels_top, leftLabels_units] at h
  apply nilpotent_of_adjoint_le (k := k) (n := m+n)
  rw [Function.iterate_add_apply]
  exact ((adjointSubcategory_mono.iterate m) h).trans t

variable [CharZero k]

/-- Morita comparisons are compatible with tensor products. -/
theorem HaveEquivalentCenters.deligne (a : HaveEquivalentCenters k C P)
    (b : HaveEquivalentCenters k D R) :
    HaveEquivalentCenters k (FusionProduct k C D) (FusionProduct k P R) := by
  obtain ⟨e⟩ := a.nonempty_linearBraidedEquivalence
  obtain ⟨f⟩ := b.nonempty_linearBraidedEquivalence
  let p := Witt.centerTensorProduct k C D
  let q := (Witt.centerTensorProduct k P R).precompose
    (X' := Witt.center k C) (Y' := Witt.center k D) e f
  exact ofLinear (p.compare q)

/-- EGNO 9.8.4, closure under Deligne tensor products. -/
theorem IsWeaklyGroupTheoreticalFusion.deligne (a : IsWeaklyGroupTheoreticalFusion k C)
    (b : IsWeaklyGroupTheoreticalFusion k D) :
    IsWeaklyGroupTheoreticalFusion k (FusionProduct k C D) := by
  obtain ⟨X,nil,e⟩ := a
  obtain ⟨Y,nil',f⟩ := b
  exact weaklyGroupTheoretical_of_nilpotentPartner (nil.deligne k nil') (e.deligne f)

end CatLib
