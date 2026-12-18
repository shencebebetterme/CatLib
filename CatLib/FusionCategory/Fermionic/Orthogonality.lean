/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:18:23 +08:00
-/
module

public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.FusionCategory.Fermionic.Translation

/-! # Orthogonality modulo the fermion -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Sector
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "D" => ∑ a : L, d a ^ 2

variable (B : Sector r)

omit [Fintype L] in
theorem translate (i j k : L) :
    fusionMultiplicity ℂ (B.flip i).rep j.rep (B.flip k).rep =
      fusionMultiplicity ℂ i.rep j.rep k.rep := by
  let e := whiskerRightIso (B.rep i) j.rep ≪≫ α_ _ _ _
  exact (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq.trans
    (tensorSimplePerm_multiplicity B.f.rep B.fermion.square.some k _)

theorem at_unit (i j : L) :
    (fusionMultiplicity ℂ i.rep (fusionDualClass ℂ j).rep (u).rep : ℂ) =
      if i = j then 1 else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) (fusionMultiplicity_unit ℂ i (fusionDualClass ℂ j))
  simpa only [Int.cast_natCast, fusionDualClass_involutive ℂ j, apply_ite Int.cast,
    Int.cast_one, Int.cast_zero] using h

theorem orthogonal (i j : L) :
    ∑ a : L, S i a * conj (S j a) =
      (if i = j then D else 0) + (if B.flip i = j then D else 0) := by
  have ne : u ≠ B.f := B.vacuum ▸ (B.free u).symm
  have e (l : L) : (if ∀ Y, Centralizes l.rep Y then d l * D else 0) =
      (if l = u then D else 0) + (if l = B.f then D else 0) := by
    rw [B.center]
    by_cases hu : l = u
    · subst l
      have one : d u = 1 := ribbonDimension_vacuum_over ℂ r
      simp [one, ne]
    by_cases hf : l = B.f
    · subst l
      simp [hu, B.dim]
    simp [hu, hf]
  have other := B.translate (B.flip i) (fusionDualClass ℂ j) u
  rw [B.twice, B.vacuum] at other
  rw [gram]
  simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, other, at_unit, ite_mul, one_mul, zero_mul]

end CatLib.Fermionic.Sector
