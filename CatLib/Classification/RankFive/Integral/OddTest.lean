/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:47:23 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.UnrestrictedSieve
public import CatLib.FusionCategory.Codegree.EigenvectorTest
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.Indicators.FrobeniusSchur

/-! # An integral test for the odd-codegree indicator identity

For the integral case in S. Palcoux, *Grothendieck rings of complex
fusion categories: rank 5*, §8, pp. 16–17, use the identity of Lemma 4.3
on a whole eigenspace of the integral Casimir. This avoids adjoining
the quadratic character values. The sum of at most three integer
eigenvectors forces a multiple of a self-dual indicator to equal
another simple indicator. The latter has modulus at most one.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Integral
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Matrix
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- An integer column and its eigenvalue. -/
structure Column where
  degree : ℕ
  entries : Fin 5 → ℤ

def Column.OddEigenvector (a : Column) (r : Record) : Prop :=
  a.degree % 2 = 1 ∧ r.rule.codegreeMatrix *ᵥ a.entries = (a.degree : ℤ) • a.entries

instance (a : Column) (r : Record) : Decidable (a.OddEigenvector r) := by
  unfold Column.OddEigenvector
  infer_instance

/-- The sum has nonzero coefficients only at the vacuum, `i` and `j`. -/
structure OddTest where
  i : Fin 5
  j : Fin 5
  weight : ℕ
  x : Column
  y : Column
  z : Column

def OddTest.Valid (t : OddTest) (r : Record) : Prop :=
  t.i ≠ 0 ∧ t.j ≠ 0 ∧ r.flip.atLabel t.i = t.i ∧ 2 ≤ t.weight ∧
  t.x.OddEigenvector r ∧ t.y.OddEigenvector r ∧ t.z.OddEigenvector r ∧
  ∀ k, t.x.entries k + t.y.entries k + t.z.entries k =
    (if k = 0 then (t.weight : ℤ) else 0) + (if k = t.i then (t.weight : ℤ) else 0) -
    (if k = t.j then 1 else 0)

instance (t : OddTest) (r : Record) : Decidable (t.Valid r) := by
  unfold OddTest.Valid
  infer_instance

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : Record} (w : Numbered C r)

include w in
theorem Numbered.odd_violation (p : PivotalStructure C) (t : OddTest) (h : t.Valid r) :
    ∃ (χ : GrothendieckRing C →+* ℂ) (f : ℕ), dualCodegree χ = f ∧ Odd f ∧
      ∑ i : SimpleClass C, secondIndicator p i.rep * χ (GrothendieckRing.of i.rep) ≠ 1 := by
  by_contra! identity
  obtain ⟨hi,hj,self,large,x,y,z,values⟩ := h
  have rank : Fintype.card (SimpleClass C) = 5 := (Fintype.card_congr w.e.symm).trans (Fintype.card_fin _)
  let v (k : Fin 5) := secondIndicator p (w.e k).rep - (if k = 0 then 1 else 0)
  have base : v 0 = 0 := by
    unfold v
    rw [w.unit,secondIndicator_iso p (fusionUnitClassRepIso ℂ),secondIndicator_unit]
    simp
  have vanish (a : Column) (eig : a.OddEigenvector r) :
      ∑ k, v k * (a.entries k : ℂ) = 0 := by
    refine Codegree.test_eigenvector (grothendieck_comm rank) w.e v (f := a.degree) ?_ _
      (by rw [w.rule]; exact eig.2)
    intro χ degree
    have row := identity χ a.degree degree (Nat.odd_iff.mpr eig.1)
    rw [← w.e.sum_comp] at row
    have vac : χ (GrothendieckRing.of (w.e 0).rep) = 1 := by
      rw [w.unit,GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ)]
      rw [GrothendieckRing.of_unit,map_one]
    simp only [v,sub_mul,Finset.sum_sub_distrib,row,ite_mul,one_mul,zero_mul]
    simp [vac]
  have all : ∑ k, v k * ((t.x.entries k + t.y.entries k + t.z.entries k : ℤ) : ℂ) = 0 := by
    simp only [Int.cast_add,mul_add,Finset.sum_add_distrib,vanish _ x,vanish _ y,vanish _ z,add_zero]
  simp [values,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_ite,base] at all
  have dual : w.e t.i = fusionDualClass ℂ (w.e t.i) := by
    simpa only [self] using (w.laws.simple_labels ℂ w.e w.rule).2 t.i
  let iso : (w.e t.i).rep ≅ ((w.e t.i).repᘁ : C) :=
    eqToIso (congrArg SimpleClass.rep dual) ≪≫ fusionDualClassRepIso ℂ _
  have wi : ‖v t.i‖ = 1 := by
    rcases secondIndicator_selfDual p _ iso with f|f <;> simp [v,hi,f]
  have wj : ‖v t.j‖ ≤ 1 := by
    rcases secondIndicator_simple p (w.e t.j).rep with f|f|f <;> simp [v,hj,f]
  have eq : v t.i * (t.weight : ℂ) = v t.j := sub_eq_zero.mp all
  rw [← eq,norm_mul,wi,one_mul,Complex.norm_natCast] at wj
  have bad : t.weight ≤ 1 := by exact_mod_cast wj
  omega


theorem valid70 : OddTest.Valid
    ⟨1,2,2,⟨5,![1,1,-1,-1,1]⟩,⟨7,![1,1,0,1,-1]⟩,⟨7,0⟩⟩ Extra.dim70.record :=
  by decide +kernel

theorem valid78 : OddTest.Valid
    ⟨1,3,3,⟨3,![2,2,-2,0,0]⟩,⟨13,![1,1,2,-1,0]⟩,⟨3,0⟩⟩ Residual.dim78.record :=
  by decide +kernel

theorem valid110 : OddTest.Valid
    ⟨1,4,5,⟨11,![1,1,2,2,-1]⟩,⟨5,![4,4,-2,-2,0]⟩,⟨5,0⟩⟩ Residual.dim110.record :=
  by decide +kernel

theorem valid156 : OddTest.Valid
    ⟨3,4,3,⟨13,![1,1,1,3,-1]⟩,⟨3,![2,-1,-1,0,0]⟩,⟨3,0⟩⟩ Residual.dim156.record :=
  by decide +kernel

theorem valid1806 : OddTest.Valid
    ⟨1,4,21,⟨43,![1,1,2,6,-1]⟩,⟨7,![6,6,12,-6,0]⟩,⟨3,![14,14,-14,0,0]⟩⟩
    Residual.dim1806.record := by decide +kernel

end CatLib.RankFive.Integral
