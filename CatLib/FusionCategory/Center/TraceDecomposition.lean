/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:09:18 +08:00
-/
module

public import CatLib.FusionCategory.Center.Fusion
public import CatLib.TensorCategory.Pivotal.PivotalIntegrality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Pivotal trace of a diagonal endomorphism of a central object -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

/-- If an endomorphism acts by `c i` on each summand of a central biproduct, its
underlying pivotal trace is the sum of the scalar multiples of their dimensions. -/
theorem diagonal_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PivotalStructure C) {Z : Center C} {B : ι → Center C}
    (e : Z ≅ ⨁ B) (f : Z ⟶ Z) (c : ι → ℂ)
    (hc : ∀ i, (biproduct.ι B i ≫ e.inv) ≫ f = c i • (biproduct.ι B i ≫ e.inv)) :
    FusionCenter.underlyingPivotalTrace ℂ p Z f = ∑ i, c i * pivotalDimension ℂ p (B i).1 := by
  let ι (i) := biproduct.ι B i ≫ e.inv
  let π (i) := e.hom ≫ biproduct.π B i
  have hi (i) : ι i ≫ π i = 𝟙 _ := by simp [ι, π]
  have total : ∑ i, π i ≫ ι i = 𝟙 Z := by
    simp only [π, ι, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π B _)]; rw [← Preadditive.sum_comp, biproduct.total]
    simp
  have decomp : ∑ i, c i • (π i ≫ ι i) = f := by
    calc
      _ = ∑ i, (π i ≫ ι i) ≫ f := Finset.sum_congr rfl fun i _ => by
        rw [Category.assoc (π i) (ι i) f, show ι i ≫ f = c i • ι i from hc i, Linear.comp_smul]
      _ = _ := by rw [← Preadditive.sum_comp, total, Category.id_comp]
  rw [← decomp, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  apply congrArg (c i * ·)
  apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
  change leftQuantumTrace (((π i).f ≫ (ι i).f) ≫ p.iso.hom.app Z.1) = p.dim (B i).1
  rw [Category.assoc, leftQuantumTrace_cyclic]
  have hn : (π i).f ≫ p.iso.hom.app (B i).1 = p.iso.hom.app Z.1 ≫ (doubleDual C).map (π i).f :=
    p.iso.hom.naturality (π i).f
  rw [Category.assoc, ← hn, ← Category.assoc, ← Center.comp_f, hi, Center.id_f, Category.id_comp]
  rfl

end CatLib.FusionCenter
