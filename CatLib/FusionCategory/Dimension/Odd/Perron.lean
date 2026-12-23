/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:37:20 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Odd.Small
public import CatLib.FusionCategory.Sphericalization.PositivePivot
public import CatLib.FusionCategory.FusionCategoryIntegrality

/-! # Odd global Frobenius–Perron dimension -/

@[expose] public section
noncomputable section
namespace CatLib.OddDimension
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "v" => fusionUnitClass (C:=Center C) ℂ

variable {n : ℕ} (odd : Odd n) (dim : fusionGlobalFPDim (C:=C) ℂ = n)
include odd dim

theorem data : ∃ D : Data C, D.mass = n ∧ ∀ i, fusionFPDim ℂ i.rep = (D.d i : ℝ) := by
  have hw : IsWeaklyIntegralFusion (C:=C) ℂ := ⟨(n:ℤ),by exact_mod_cast dim⟩
  obtain ⟨p,⟨hs,hp⟩⟩ := hw.existsUnique_positivePivot.exists
  have hi := isIntegralFusion_of_odd_globalFPDim (C:=C) ℂ (n:=(n:ℤ))
    (by exact_mod_cast odd) (by exact_mod_cast dim)
  have h (i : I) : ∃ a : ℕ, fusionFPDim ℂ i.rep = a := by
    obtain ⟨a,e⟩ := hi i.rep
    have pos := fusionFPDim_rep_pos ℂ i
    rw [e] at pos
    exact ⟨a.toNat,e.trans (by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by exact_mod_cast pos.le)])⟩
  choose d hd using h
  have eq : ∑ i : I, d i ^ 2 = n := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (I))] at dim
    simp only [Equiv.refl_apply,hd] at dim
    exact_mod_cast dim
  exact ⟨⟨p,hs,d,fun i => by rw [hp,hd,Complex.ofReal_natCast],eq.symm ▸ odd⟩,eq,hd⟩

omit [Fintype (SimpleClass C)] in
theorem odd_dimensions : ∀ i : I, ∃ a : ℕ, Odd a ∧ fusionFPDim ℂ i.rep = a := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨D,_,e⟩ := data odd dim
  exact fun i => ⟨_,D.odd_simple i,e i⟩

omit [Fintype (SimpleClass C)] in
theorem rank : ∃ q : ℕ, n = Nat.card I + 16*q := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨D,rfl,_⟩ := data odd dim
  exact D.mass_rank

omit [Fintype (SimpleClass C)] in
theorem commutative (small : Nat.card I ≤ 12) : IsMulCommutative (GrothendieckRing C) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨D,_⟩ := data odd dim
  exact D.commutative small

end CatLib.OddDimension
