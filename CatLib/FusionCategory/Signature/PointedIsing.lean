/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:53:52 +08:00
-/
module

public import CatLib.FusionCategory.Signature.IsingFamily
public import CatLib.FusionCategory.Signature.Pointed.Primary
public import CatLib.FusionCategory.ModularHeight.CyclicChargePointed
public import CatLib.FusionCategory.Witt.FermionAnisotropy
public import CatLib.FusionCategory.Witt.NilpotentDouble

/-! # Intersection of the Ising cycle with pointed classes -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open Fermionic Witt Pointed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {ι : Type*} {x : ι → WittGroup ℂ}
local notation "J" => Witt.classOf Ising.model

open CategoryTheory MonoidalCategory FusionCenter

theorem pointed_integral {y : WittGroup ℂ} (h : y ∈ pointedSubgroup ℂ) :
    ∃ X : Model ℂ, classOf X = y ∧ IsIntegralFusion (C:=X.C) ℂ := by
  obtain ⟨_,X,e,p,_⟩ := presents_iff.mp h
  exact ⟨X,e,integral_of_pointed ℂ p⟩

theorem ising_not_integral : ¬ IsIntegralFusion (C:=Ising.model.C) ℂ := by
  let i := (GradedVec.simpleClassEquiv ℂ : Ising.Label ≃ SimpleClass Ising.Category) 2
  have p := (Ising.spinData false).positive (by simp [Ising.spinSign])
  have q := p i
  change ribbonSimpleDimension (Ising.signedRibbon false) i = _ at q
  unfold i at q
  rw [Ising.signedDimension,Ising.dimension_spin] at q
  simp only [Ising.spinSign,Bool.false_and,Bool.false_eq_true,ite_false,Units.val_one,one_mul] at q
  intro h
  obtain ⟨m,e⟩ := h i.rep
  have u : √(2:ℝ) = (m:ℝ) := (Complex.ofReal_injective q).trans e
  exact irrational_sqrt_two.ne_int m u

theorem ising_not_pointed : (J) ∉ pointedSubgroup ℂ := by
  intro h
  obtain ⟨X,e,p⟩ := pointed_integral h
  obtain ⟨Y,r,a,y⟩ := exists_anisotropic_reduction X
  have z := generator.anisotropic (Ising.ζ_primitive.ne_one (by decide))
  obtain ⟨F⟩ := anisotropic_unique (e.symm.trans y) z a
  apply ising_not_integral
  intro V
  let G := F.equiv.functor
  obtain ⟨m,u⟩ := r.integral p (G.obj V)
  exact ⟨m,(fusionFPDim_map ℂ G (fun A B => (Functor.Monoidal.μIso G A B).symm)
    (Functor.Monoidal.εIso G).symm V).symm.trans u⟩

/-- The square of the standard Ising class has a pointed representative
of dimension four, obtained by reversing the class of charge ζ¹⁴. -/
theorem square_presents : Presents (2 • (J)) 4 := by
  obtain ⟨X,f,e⟩ := representatives 14
  let := SimpleClass.fintype ℂ X.C
  obtain ⟨r,p,z⟩ := f.ribbon
  have v : Ising.ζ ^ 14 = (Ising.ζ ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact Ising.ζ_pow_sixteen)
  have pt := ModularHeight.pointed_of_negative_eighth (X:=X) p (z.trans v) f.dim
  have u : classOf X = -(2 • (J)) := by
    rw [e,eq_neg_iff_add_eq_zero,← add_smul]
    exact period
  have a : Presents (-(2 • (J))) 4 := ⟨X,u,pt,by simpa using f.dim⟩
  simpa using a.neg

theorem square_pointed : 2 • (J) ∈ pointedSubgroup ℂ :=
  presents_iff.mpr ⟨4,square_presents⟩

/-- The even generator, as a pseudounitary class with specified charge. -/
def isingSquare : unitary := ⟨_,square_presents.pseudo⟩

theorem phase_isingSquare : Pointed.phase isingSquare = Ising.ζ ^ 2 := by
  obtain ⟨U,g,w⟩ := representatives 2
  let := SimpleClass.fintype ℂ U.C
  obtain ⟨s,t,u⟩ := g.ribbon
  exact (charge_eq (x := isingSquare) t w).trans u

theorem pointed_intersection :
    AddSubgroup.zmultiples (J) ⊓ pointedSubgroup ℂ = AddSubgroup.zmultiples (2 • (J)) := by
  apply le_antisymm
  · rintro y ⟨e,h⟩
    obtain ⟨a,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp e
    have p := (pointedSubgroup ℂ).zsmul_mem square_pointed (a/2)
    rw [← natCast_zsmul,← mul_smul] at p
    have u := (pointedSubgroup ℂ).sub_mem h p
    rw [← sub_smul,show a-a/2*(↑(2:ℕ):ℤ) = a%2 by omega] at u
    have z : a%2 = 0 := by
      by_contra ne
      rw [show a%2 = 1 by omega,one_smul] at u
      exact ising_not_pointed u
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨a/2,by
      rw [← natCast_zsmul,← mul_smul,show a/2*(↑(2:ℕ):ℤ) = a by omega]⟩
  rw [AddSubgroup.zmultiples_le]
  exact ⟨AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _,square_pointed⟩

end CatLib.Signature
