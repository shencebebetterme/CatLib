/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:44:11 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.Adjoint
public import CatLib.Models.WZW.SpecialLinearFour.IsingCoefficients
public import CatLib.FusionCategory.ModularHeight.IsingReversed

/-! # Branching of the level-four adjoint extension of A₃

With reversed braiding, the local Ising category has spin twist ζ⁻¹⁵.
The numbers of all ambient summands follow from the twist, the Gram
relation for local induction, and the Frobenius–Perron dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour
open CategoryTheory MonoidalCategory FusionCenter ModularHeight Witt
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def ambient : Witt.Model ℂ := Witt.ofCategory ℂ S (quantumModel typeA 4).nondegenerate

def reversed : Witt.Model ℂ := ambient.reverse

def reversedRibbon : RibbonStructure reversed.C := reverseRibbon (X := ambient) R

theorem reversed_positive : PositiveRibbon reversedRibbon :=
  reverse_positive (X := ambient) S_positive

theorem primitive_fifteen : IsPrimitiveRoot (Ising.ζ ^ 15) 16 :=
  Ising.ζ_primitive.pow_of_coprime 15 (by decide)

private def packaged {t : DynkinType} {k : ℕ} (m : WZW.Model t k) : Witt.Model ℂ :=
  Witt.ofCategory ℂ m.C m.nondegenerate

private def rev {t : DynkinType} {k : ℕ} (m : WZW.Model t k) : Witt.Model ℂ := (packaged m).reverse

private def revRibbon {t : DynkinType} {k : ℕ} (m : WZW.Model t k) :
    RibbonStructure (rev m).C :=
  reverseRibbon (X := packaged m) (RibbonCategory.ribbon (C := m.C))

private theorem rev_charge {t : DynkinType} {k : ℕ} (m : WZW.Model t k)
    (hr : PositiveRibbon (RibbonCategory.ribbon (C := m.C)))
    (ch : ∀ [Fintype (SimpleClass m.C)],
      multiplicativeCentralCharge (RibbonCategory.ribbon (C := m.C)) = Ising.ζ ^ 15)
    [Fintype (SimpleClass (rev m).C)] :
    multiplicativeCentralCharge (revRibbon m) = (Ising.ζ ^ 15)⁻¹ := by
  let : Fintype (SimpleClass (packaged m).C) := inferInstanceAs (Fintype (SimpleClass (rev m).C))
  let : Fintype (SimpleClass m.C) := inferInstanceAs (Fintype (SimpleClass (packaged m).C))
  exact (reverse_charge (X := packaged m) hr).trans
    ((congrArg conj ch).trans (Complex.inv_eq_conj
      (primitive_fifteen.norm'_eq_one (by decide))).symm)

theorem reversed_charge [Fintype (SimpleClass reversed.C)] :
    multiplicativeCentralCharge reversedRibbon = (Ising.ζ ^ 15)⁻¹ :=
  rev_charge (quantumModel typeA 4) S_positive (fun [_] => S_charge)

private theorem orig_twist {Y : S} {z : ℂ}
    (e : reversedRibbon.θ.hom.app Y = z⁻¹ • 𝟙 Y) (nz : z ≠ 0) :
    R.θ.hom.app Y = z • 𝟙 Y := by
  change R.θ.inv.app Y = _ at e
  apply (cancel_epi (R.θ.inv.app Y)).mp
  erw [Iso.inv_hom_id_app, e, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    inv_smul_smul₀ nz]
  rfl

private theorem table_of_rows (A : S)
    (h : ∀ a, Module.finrank ℂ ((labels a).rep ⟶ A) = vacuum a)
    (P : Fin 3 → reversed.C)
    (v : Nonempty (P 0 ≅ A))
    (tw : ∀ i, reversedRibbon.θ.hom.app (P i) =
      (![1,-1,(Ising.ζ ^ 15)⁻¹] i : ℂ) • 𝟙 (P i))
    (norm : ∀ i, Module.finrank ℂ (P i ⟶ P i) = Module.finrank ℂ (A ⟶ A))
    (fp : fusionFPDim ℂ (P 1) = fusionFPDim ℂ A) :
    ∀ i a, Module.finrank ℂ ((labels a).rep ⟶ P i) = (table i).count (code a) := by
  intro i
  fin_cases i
  · intro a
    exact (Linear.homCongr ℂ (Iso.refl (labels a).rep) v.some).finrank_eq.trans
      ((h a).trans (vacuum_table a))
  · refine fermion_table ?_ ((norm 1).trans (vacuum_norm h)) (fp.trans (vacuum_fpDim h))
    refine orig_twist ?_ (by norm_num)
    rw [inv_neg,inv_one]
    exact tw 1
  · exact spin_table (orig_twist (tw 2) (primitive_fifteen.ne_zero (by decide)))
      ((norm 2).trans (vacuum_norm h))

/-- The three full branching columns of the reversed adjoint extension. -/
theorem exists_ising_branches :
    ∃ (A : reversed.C) (_ : MonObj A) (h : IsConnectedEtaleAlgebraObject ℂ A)
      (n : IsingNumbering (reversed.condense A h)
        (localPositiveRibbon (X := reversed) reversed_positive A h) ((Ising.ζ ^ 15)⁻¹)),
      ∀ i a, Module.finrank ℂ ((labels a).rep ⟶ (n.e i).rep.obj.A) =
        (table i).count (code a) := by
  obtain ⟨A,m,hA,h⟩ := exists_adjoint
  let B : reversed.C := A
  let mb : MonObj B := m
  have hB : IsConnectedEtaleAlgebraObject ℂ B := by
    let := hA.1.1
    exact ⟨⟨RightModules.commutative_reverse A,hA.1.2⟩,hA.2⟩
  let := SimpleClass.fintype ℂ reversed.C
  have half : fusionGlobalFPDim (C := reversed.C) ℂ = (2 * fusionFPDim ℂ B) ^ 2 := by
    change fusionGlobalFPDim (C := S) ℂ = (2 * fusionFPDim ℂ A) ^ 2
    rw [S_globalFPDim, vacuum_fpDim h]
    ring
  exact ⟨B,mb,hB,ising_table_of_half (X := reversed)
    reversed_positive B hB reversed_charge primitive_fifteen.inv half
    (fun a => (labels a).rep) (fun i a => (table i).count (code a))
    (table_of_rows A h)⟩

end CatLib.WZW.SpecialLinearFour
