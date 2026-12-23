/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:33:27 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Odd.Duality

/-! # Pairing all the nonunit labels in odd dimension -/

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

theorem dual_unit : fusionDualClass ℂ (u) = u := by
  apply (simpleFusionMatrix_linearIndependent ℂ).injective
  rw [simpleFusionMatrix_dual,simpleFusionMatrix_unit,Matrix.transpose_one]

/-- Pick one representative of each nontrivial dual pair. -/
def pairs (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] :=
  univ.filter fun i : SimpleClass C => Fintype.equivFin _ i < Fintype.equivFin _ (fusionDualClass ℂ i)

theorem nonunit {i : I} (hi : i ∈ pairs C) : i ≠ u := by
  intro e
  have t := (mem_filter.mp hi).2
  rw [e,dual_unit] at t
  exact lt_irrefl _ t

theorem d_unit (D : Data C) : D.d (u) = 1 := by
  have t := D.value (u)
  have h : (D.d (u) : ℂ) = 1 := t.symm.trans
    ((congrArg _ (pivotalDimension_iso D.p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit D.p))
  exact_mod_cast h

namespace Data
variable (D : Data C)
theorem dual (i : I) : D.d (fusionDualClass ℂ i) = D.d i := by
  have t := pivotalDimension_dual_conj D.p i
  rw [D.value,D.value,map_natCast] at t
  exact_mod_cast t

include D in
theorem pair_sum (f : I → ℕ) (h : ∀ i, f (fusionDualClass ℂ i) = f i) :
    ∑ i, f i = 2*(∑ i ∈ pairs C, f i) + f (u) := by
  have split : univ.erase (u) = (pairs C) ∪ (pairs C).image (fusionDualClass ℂ) := by
    ext i
    simp only [mem_erase,mem_univ,and_true,mem_union]
    constructor
    · intro ne
      have q := (Fintype.equivFin _).injective.ne (D.nonselfdual i ne)
      rcases lt_or_gt_of_ne q with lt|lt
      · right
        refine mem_image.mpr ⟨fusionDualClass ℂ i,mem_filter.mpr ⟨mem_univ _,?_⟩,
          fusionDualClass_involutive ℂ i⟩
        rw [fusionDualClass_involutive]
        exact lt
      exact .inl (mem_filter.mpr ⟨mem_univ _,lt⟩)
    rintro (hi|hi)
    · exact nonunit hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [← (dual_unit (C:=C))]
    exact (fusionDualClass_involutive ℂ).injective.ne (nonunit hj)
  have dj : Disjoint (pairs C) ((pairs C).image (fusionDualClass ℂ)) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨j,mem,rfl⟩ := mem_image.mp hj
    have a := (mem_filter.mp hi).2
    rw [fusionDualClass_involutive] at a
    exact a.not_ge (mem_filter.mp mem).2.le
  rw [← sum_erase_add _ f (mem_univ (u)),split,sum_union dj,
    sum_image (fusionDualClass_involutive ℂ).injective.injOn,two_mul]
  simp_rw [h]

include D in
theorem pair_count : Nat.card I = 2*(pairs C).card+1 := by
  simpa [Nat.card_eq_fintype_card] using D.pair_sum (fun _ => 1) (fun _ => rfl)

theorem odd_simple (i : I) : Odd (D.d i) := by
  let j := fusionDualClass ℂ i
  let X := (i.repᘁ : C)
  let Z := i.rep ⊗ X
  let e : j.rep ≅ X := @SimpleClass.repOfIso _ _ _ X (simple_rightDual ℂ i.rep)
  have dim : D.size Z = D.d i ^ 2 := by
    have t := D.object_dim Z
    unfold Z at t
    have h : pivotalDimension ℂ D.p j.rep = pivotalDimension ℂ D.p X :=
      congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (pivotalDimension_iso D.p e)
    rw [pivotalDimension_tensor,← h,D.value,D.value] at t
    unfold j at t
    rw [D.dual] at t
    rw [sq]
    exact_mod_cast t.symm
  let f (l : I) := Module.finrank ℂ (l.rep ⟶ Z) * D.d l
  have h (l : I) : f (fusionDualClass ℂ l) = f l := by
    let a : (fusionDualClass ℂ l).rep ≅ (l.repᘁ : C) := @SimpleClass.repOfIso _ _ _ (l.repᘁ : C) (simple_rightDual ℂ l.rep)
    let b : (Zᘁ : C) ≅ Z := rightDualTensorIso i.rep X ≪≫ whiskerRightIso (D.p.iso.app i.rep).symm X
    unfold f
    rw [D.dual,(Linear.homCongr ℂ a b.symm).finrank_eq,rightDual_hom_finrank]
  have one : f (u) = 1 := by
    have q := fusionMultiplicity_unit ℂ i j
    rw [ite_eq_left (fusionDualClass_involutive ℂ i).symm] at q
    unfold f
    rw [d_unit,mul_one]
    unfold Z
    rw [(Linear.homCongr ℂ (Iso.refl (u).rep) (whiskerLeftIso i.rep e.symm)).finrank_eq]
    exact_mod_cast q
  have q : D.d i ^ 2 = 2*(∑ l ∈ pairs C, f l)+1 := dim.symm.trans ((D.pair_sum f h).trans (by rw [one]))
  exact (Nat.odd_mul.mp (show Odd (D.d i * D.d i) by rw [← sq,q]; exact ⟨_,rfl⟩)).1

/-- Each nonunit pair of odd dimensions contributes two modulo sixteen. -/
theorem mass_rank : ∃ q : ℕ, D.mass = Nat.card I + 16*q := by
  have step (i : I) : ∃ k : ℕ, D.d i ^ 2 = 8*k+1 := by
    obtain ⟨a,e⟩ := D.odd_simple i
    obtain ⟨k,h⟩ := Nat.even_mul_succ_self a
    refine ⟨k,?_⟩
    rw [e]
    nlinarith
  choose k h using step
  refine ⟨∑ i ∈ pairs C, k i,?_⟩
  rw [mass,D.pair_sum _ (fun i => congrArg (· ^ 2) (D.dual i)),D.pair_count,d_unit,one_pow]
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one]
  ring

end Data
end CatLib.OddDimension
