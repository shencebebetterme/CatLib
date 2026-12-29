/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:42:43 +08:00
-/
module

public import CatLib.Modular.HopfLinkCharacters

/-! # Translating Hopf links and twists by an involution

The ratio of the two translated twists is controlled by the same
Hopf-link character that acts on the S-matrix rows. The formulas do
not require nondegeneracy or positivity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)
    (j : SimpleClass C) (sq : j.rep ⊗ j.rep ≅ 𝟙_ C)
local notation "L" => SimpleClass C
local notation "P" => tensorSimplePerm j.rep sq
local notation "T" => twistScalar ℂ r
local notation "S" => r.sMatrix ℂ
local notation "D" => ribbonSimpleDimension r
local notation "χ" => hopfLinkCharacter r

theorem sMatrix_tensorSimplePerm (b i : L) :
    S ((P) b) i = χ i (of j.rep) * S b i := by
  have eq : χ i (of ((P) b).rep) = χ i (of j.rep) * χ i (of b.rep) := by
    rw [of_iso (tensorSimplePermRep _ _ _),of_tensor,map_mul]
  rw [hopfLinkCharacter_simple,hopfLinkCharacter_simple r i b,← mul_div_assoc,
    div_left_inj' (ribbonDimension_ne_zero r i)] at eq
  rw [sMatrix_swap,sMatrix_swap r b i,eq]

theorem twist_tensorSimplePerm (b : L) :
    T ((P) b) * D j = T j * T b * χ b (of j.rep) := by
  have mult (i : L) : fusionMultiplicity ℂ j.rep b.rep i.rep =
      if i = (P) b then 1 else 0 := by
    unfold fusionMultiplicity
    rw [(Linear.homCongr ℂ (Iso.refl _) (tensorSimplePermRep _ sq b).symm).finrank_eq,
      simpleClass_hom_finrank]
  have dim : D ((P) b) = D j * D b := by
    simp only [simpleDimension_pivotal]
    let p := r.toBraidingTwist.toPivotal
    have t := congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm
      (pivotalDimension_iso p (tensorSimplePermRep _ sq b))
    exact t.trans (pivotalDimension_tensor ℂ p _ _)
  have eq := sMatrix_balancing_sum r j b
  simp only [mult,ite_mul,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,ribbonTrace_id_eq_ribbonSimpleDimension,dim] at eq
  rw [hopfLinkCharacter_simple,ribbonTrace_id_eq_ribbonSimpleDimension,← mul_div_assoc,
    eq_div_iff (ribbonSimpleDimension_ne_zero r b),sMatrix_swap r b j,eq,mul_assoc]

end CatLib.FusionCenter
