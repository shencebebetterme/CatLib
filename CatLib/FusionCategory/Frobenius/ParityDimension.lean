/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:51:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityTrace

/-! # Neutral dimension and divisibility in the restricted exchange corner -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Exchange
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {D : Cut ℂ A}
local notation "L" => LinearTensorProduct ℂ A A
local notation "P" => Pair D

open BlockMorita LocalBlock LocalTrace
variable {U V J : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    {E : ObjectProperty A} [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E]

namespace OrbitData
variable [Simple J] (d : OrbitData u v J E)
local notation "B" => d.admissible.Total
local notation "I" => d.admissible.incl
local notation "H" => Pair d.cut
local notation "M" => orbit E J
local notation "N" => rightOrbit (Jᘁ : A) E
local notation "F" => rightOrbit (Jᘁ : A) (orbit E J)

attribute [local instance] simple_odd FusionGrading.neutralFusionCategory

def evenLabel (ij : RestrictedLabels E × RestrictedLabels F) : Pair.Labels d.cut :=
  ⟨(false,ij.1.val,ij.2.val),ij.1.property,ij.2.property⟩

def evenEquiv : RestrictedLabels E × RestrictedLabels F ≃
    {i : SimpleClass B // d.admissible.grading.degree i = 1} := by
  let f : RestrictedLabels E × RestrictedLabels F →
      {i : SimpleClass B // d.admissible.grading.degree i = 1} :=
    fun ij => ⟨d.admissible.equiv (d.evenLabel ij),d.admissible.degree _⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have e := d.admissible.equiv.injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg (fun t => t.val.2.1) e))
      (Subtype.ext (congrArg (fun t => t.val.2.2) e))
  · rintro ⟨i,hi⟩
    obtain ⟨⟨⟨g,x,y⟩,h⟩,rfl⟩ := d.admissible.equiv.surjective i
    rw [d.admissible.degree] at hi
    cases g
    · exact ⟨(⟨x,h.1⟩,⟨y,h.2⟩),rfl⟩
    · exact (show (-1 : ℤˣ) ≠ 1 by decide) hi |>.elim

omit [Simple J] [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E] in
theorem sum_restricted (u : Retract U (𝟙_ A)) (Q : ObjectProperty A)
    [Fintype (SimpleClass A)] :
    restrictedDimension u u Q = ∑ i : RestrictedLabels Q, blockNorm ℂ u u i.val := by
  unfold restrictedDimension
  erw [← Finset.sum_filter,Finset.sum_subtype (p := fun i : SimpleClass A => Q i.rep) _
    (fun _ => by simp)]

theorem neutral_product (t : ∀ i : SimpleClass (d.admissible.grading.Component 1),
    i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso ℂ t = restrictedDimension u u E * restrictedDimension v v F := by
  let := SimpleClass.fintype ℂ A
  let s := simpleDoubleDualIso (C := B) ℂ
  erw [← d.admissible.grading.componentNorm_one s t, FusionGrading.componentNorm,
    ← Finset.sum_filter,Finset.sum_subtype (p := fun i => d.admissible.grading.degree i = 1)
      _ (fun _ => by simp),sum_restricted,sum_restricted,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  symm
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv d.evenEquiv _ _ ?_
  intro ij
  exact (d.even_norm (d.evenLabel ij).property _ _ (d.admissible.repIso (d.evenLabel ij))
    (s (d.evenEquiv ij).val)).symm

include d in
theorem other_diagonal :
    restrictedDimension v v F = restrictedDimension u v M := by
  symm
  exact restricted_transport u v M F v J d.hj d.supM d.supF
    (fun _ h => contract d.mem d.first h) (fun W h => ⟨W,h,⟨Retract.refl _⟩⟩)
    ⟨SimpleClass.of J,block_of_retract u v (Retract.ofIso (SimpleClass.repOfIso J)) d.hj⟩

include d in
theorem orbit_dimension : restrictedDimension u v M = restrictedDimension u u E := by
  rw [restricted_orbit u v J d.hj E d.he d.mem]
  refine restricted_opposite u v M N d.supM d.supN ?_
  intro K
  exact ⟨fun h => d.dualM h, fun h => (M).prop_of_retract
    (Retract.ofIso ((block u v).ι.mapIso (oppositeOpposite K)).symm) (d.dualN h)⟩

include d in
theorem divides
    (global : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T], Divisibility T)
    (s : J ≅ (doubleDual A).obj J) :
    IsIntegral ℤ (restrictedDimension u u E ^ 2 / blockNormOfIso ℂ u v s) := by
  let γ := d.admissible.grading
  let Y := (I).obj d.odd
  let b := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) Y).some
  let := SimpleClass.fintype ℂ (γ.Component 1)
  let t := simpleDoubleDualIso (C := γ.Component 1) ℂ
  have h := graded_divisibility global γ (faithful_of_odd γ Y d.odd_degree) t Y b
  rw [d.neutral_product, d.other_diagonal,d.orbit_dimension,← pow_two, d.odd_norm s b,← div_pow] at h
  exact IsIntegral.of_pow (by decide : 0 < 2) h

end OrbitData
end CatLib.Frobenius.Exchange
