/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:08:41 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferRestriction.Mask
public import CatLib.FusionCategory.Center.TransferRestriction.Scalar
public import CatLib.FusionCategory.Center.TransferRestriction.Trace

/-! # Two projections associated to a family of matrix units -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit.TransferRestriction
open CategoryTheory MonoidalCategory Limits Finset
open FusionCenter CharacterProjector
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option quotPrecheck false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (S : ClosedSimpleClasses ℂ C) (p : PivotalStructure C)
local notation "I" => SimpleClass C
local notation "U" => centralInductionObj ℂ (𝟙_ C)
local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
local notation "T" => transferBasis p
local notation "Q" => univ.filter S.mem
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
local notation "tr" => underlyingPivotalTrace ℂ p U

variable {J : Type*} [Fintype J] [DecidableEq J] {B : Center C} [Simple B]
    (s : J → (B ⟶ centralInductionObj ℂ (𝟙_ C))) (r : J → (centralInductionObj ℂ (𝟙_ C) ⟶ B))
    (pair : ∀ j k, s j ≫ r k = if j = k then 𝟙 B else 0)
    (o : J)
local notation "m" => (Fintype.card J)
local notation "Y" => restrict S p (r o ≫ s o)
local notation "H" => (∑ j, (r j).f ≫ (s j).f)
local notation "P" => mask S
local notation "R" => (∑ j, (s j).f ≫ mask S ≫ (r j).f)
local notation "d" => pivotalDimension ℂ p B.1
local notation "w" => (∑ i ∈ Q, pivotalDimension ℂ p i.rep ^ 2)


include pair

omit [Fintype J] [Simple B] in
theorem diagonal (j : J) : s j ≫ r j = 𝟙 B := (pair j j).trans (ite_eq_left rfl)

omit [Simple B] in
theorem full_idem : H ≫ H = H := by
  rw [Preadditive.sum_comp]
  apply sum_congr rfl
  intro j _
  rw [Preadditive.comp_sum,sum_eq_single_of_mem j (mem_univ _)]
  · have e : (s j).f ≫ (r j).f = 𝟙 _ := congrArg (fun f : B ⟶ B => f.f) (diagonal s r pair j)
    rw [Category.assoc,← Category.assoc (s j).f,e,Category.id_comp]
  intro k _ ne
  have e : (s j).f ≫ (r k).f = 0 :=
    congrArg (fun f : B ⟶ B => f.f) ((pair j k).trans (ite_eq_right ne.symm))
  rw [Category.assoc,← Category.assoc (s j).f,e,zero_comp,comp_zero]

omit [Simple B] in
theorem full_trace : pivotalScalarTrace ℂ p U.1 H = (m : ℂ)*d := by
  rw [map_sum]
  have e (j : J) : pivotalScalarTrace ℂ p U.1 ((r j).f ≫ (s j).f) = d := by
    rw [pivotalScalarTrace_cyclic,show (s j).f ≫ (r j).f = 𝟙 _ from
      congrArg (fun f : B ⟶ B => f.f) (diagonal s r pair j)]
    change quantumDimension ℂ (𝟙 _ ≫ _) = _
    rw [Category.id_comp]
    rfl
  simp only [e,sum_const,card_univ,nsmul_eq_mul]

omit [Simple B] in
theorem slice_trace (hs : p.IsSpherical) :
    pivotalScalarTrace ℂ p B.1 R * G = m * w * d := by
  rw [map_sum,sum_mul]
  have e (j : J) : pivotalScalarTrace ℂ p B.1 ((s j).f ≫ mask S ≫ (r j).f) * G = w*d := by
    rw [mask, Preadditive.sum_comp, Preadditive.comp_sum,map_sum,sum_mul,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Category.assoc,← Category.assoc,pivotalScalarTrace_cyclic,
      ← diagonalTrace_retract p hs i (s j) (r j) (diagonal s r pair j)]
    change _ = pivotalScalarTrace ℂ p ((W) i) (biproduct.ι (W) i ≫ ((r j).f ≫ (s j).f) ≫
      biproduct.π (W) i) * G
    simp only [Category.assoc]
  simp only [e,sum_const,card_univ,nsmul_eq_mul,mul_assoc]

variable {S p} (hc : Central S) {c : ℂ} (act : ∀ v : B ⟶ centralInductionObj ℂ (𝟙_ C), v ≫ restrict S p (r o ≫ s o) = c • v)
include act

omit [Simple B] [DecidableEq J] pair in
theorem full_right : H ≫ (Y).f = c • H := by
  rw [Preadditive.sum_comp,smul_sum]
  apply sum_congr rfl
  intro j _
  rw [Category.assoc,show (s j).f ≫ (Y).f = c • (s j).f from
    congrArg (fun f : B ⟶ U => f.f) (act (s j)),Linear.comp_smul]

include hc
omit [Simple B] [DecidableEq J] pair in
theorem full_left : (Y).f ≫ H = c • H := by
  rw [← full_right s r o act,Preadditive.comp_sum,Preadditive.sum_comp]
  apply sum_congr rfl
  intro j _
  exact congrArg (fun f : U ⟶ U => f.f) (commute p hc _ (r j ≫ s j))

theorem slice_square : R ≫ R = c • R := by
  rw [Preadditive.sum_comp,smul_sum]
  apply sum_congr rfl
  intro j _
  have prod (k : J) :
      ((s j).f ≫ mask S ≫ (r j).f) ≫ (s k).f ≫ mask S ≫ (r k).f =
        (if k = j then (1:ℂ) else 0) • c • ((s j).f ≫ mask S ≫ (r k).f) := by
    let t := if k = j then (1:ℂ) else 0
    have e : s k ≫ r j = t • 𝟙 B := by rw [pair]; unfold t; split <;> simp
    have eq := compress p hc (s o) (r o) (diagonal s r pair o) (s k) (r j) t e
    have f : mask S ≫ ((r j).f ≫ (s k).f) ≫ mask S = (t • (Y).f) ≫ mask S := by
      change mask S ≫ (r j ≫ s k).f ≫ mask S = _
      rw [compressed p hc,eq]
      rfl
    rw [Category.assoc,Category.assoc,← Category.assoc (r j).f,
      ← Category.assoc ((r j).f ≫ (s k).f),← Category.assoc (mask S),f,
      Linear.smul_comp,Linear.smul_comp,Linear.comp_smul,Category.assoc,
      ← Category.assoc (s j).f,show (s j).f ≫ (Y).f = c • (s j).f from
        congrArg (fun f : B ⟶ U => f.f) (act (s j)),Linear.smul_comp]
  rw [Preadditive.comp_sum]
  simp only [prod,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,ite_true]

end CatLib.InducedUnit.TransferRestriction
