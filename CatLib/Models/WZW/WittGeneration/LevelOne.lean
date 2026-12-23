/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:18:12 +08:00
-/
module

public import CatLib.Models.WZW.ALevelOne
public import CatLib.Models.WZW.SymplecticFour.Charge
public import CatLib.Models.WZW.Fields.TypeAAdjoint
public import CatLib.Models.WZW.OddOrthogonal.Signature
public import CatLib.FusionCategory.Signature.Pointed.Splitting

/-! # Pointed classes and self-braidings in the type A quantum models at level one -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Generation
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter DynkinType
open Signature Signature.Pointed
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

open ALevelOne
variable (n : ℕ) [NeZero n]
local notation "T" => A n (NeZero.pos n)

theorem dimension (a : Label n) : a.qdim = 1 := by
  rcases cases_label n a with rfl | ⟨i,rfl⟩
  · exact Weight.qdim_vacuum ..
  apply TypeA.corner (NeZero.pos n) (by decide : 1 ≤ 1) _ i.succ
  intro j h
  cases j using Fin.cases with
  | zero => simp [affineLabel,ALevelOne.fundamental]
  | succ j =>
    have ne : j ≠ i := fun e => h (congrArg Fin.succ e)
    simp [affineLabel,ALevelOne.fundamental,ne]

abbrev levelOne : Witt.Model ℂ := Witt.ofCategory ℂ (W (T) 1) (quantumModel (T) 1).nondegenerate

theorem order : fusionGlobalFPDim (C:=(levelOne n).C) ℂ = ((n+1:ℕ):ℝ) := by
  change fusionGlobalFPDim (C:=W (T) 1) ℂ = _
  rw [fusionGlobalFPDim_numbering ℂ (quantumModel (T) 1).labels]
  have card : Fintype.card (Weight (T) 1) = n+1 := (Fintype.card_congr (degree n)).trans
    (ZMod.card _)
  simp only [quantumModel_fpDim,dimension,one_pow,Finset.sum_const,Finset.card_univ,
    card,nsmul_eq_mul,mul_one]

theorem pointed : IsPointedTensorCategory (C:=(levelOne n).C) := by
  let := SimpleClass.fintype ℂ (levelOne n).C
  apply (pointed_iff_globalFPDim_eq_rank ℂ).mpr
  rw [order]
  exact congrArg Nat.cast ((ZMod.card _).symm.trans (Fintype.card_congr
    ((degree n).symm.trans (quantumModel (T) 1).labels)))

theorem presents : Presents (quantumClass (T) 1) (n+1) :=
  ⟨levelOne n,rfl,pointed n,order n⟩

def scalarA (N j : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I * j * ((N:ℂ)-j) / N)

theorem twist (a : Label n) : a.twist = scalarA (n+1) (degree n a).val := by
  apply smul_left_injective ℂ (id_nonzero (line n a))
  exact (twist_eq_weight n a).symm.trans (twist_casimir n a)

theorem crossing (a : Label n) :
    let V := ((quantumModel (T) 1).labels a).rep
    (β_ V V).hom = scalarA (n+1) (degree n a).val • 𝟙 _ := by
  have u := (quantumModel_positive (T) 1).self_braiding_eq_twist
    ((quantumModel (T) 1).labels a) ((quantumModel_fpDim a).trans (dimension n a))
  rw [Model.twistScalar_eq,twist] at u
  exact u

end CatLib.WZW.Generation
