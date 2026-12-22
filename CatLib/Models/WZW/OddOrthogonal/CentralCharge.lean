/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:54:50 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Anomaly
public import CatLib.Models.WZW.OddOrthogonal.Double
public import CatLib.Models.WZW.SymplecticFour.Charge

/-! # Categorical central charge of a WZW model -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory FusionCenter DynkinType Complex
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
variable (t : DynkinType) (k : ℕ)
local notation "O" => Weight.vacuum t k
local notation "P" => RibbonCategory.ribbon (C:=W t k)
local notation "M" => quantumModel t k
local notation "v₀" => vacuumEntry t k (O)

theorem quantum_gauss [Fintype (SimpleClass (W t k))] :
    ribbonGaussSum (P) * (v₀ : ℂ) = conj (t.anomaly k) := by
  have nv : (v₀:ℂ) ≠ 0 := ofReal_ne_zero.mpr (vacuumEntry_pos t k (O)).ne'
  apply mul_right_cancel₀ nv
  have e := congrArg (starRingEnd ℂ) (t.sts k (O) (O))
  rw [Weight.twist_vacuum,one_mul,mul_one,normalizedS_vacuum t k (O),map_mul,
    conj_ofReal,map_sum] at e
  rw [← e,ribbonGaussSum,← Equiv.sum_comp (M).labels,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have d : ribbonSimpleDimension (P) ((M).labels i) = (i.qdim : ℂ) :=
    quantumModel_qdim t k i
  rw [d,(M).twistScalar_eq,normalizedS_symmetric t k i (O),normalizedS_vacuum_qdim,
    normalizedS_vacuum,inv_eq_conj (Weight.norm_twist i)]
  simp only [map_mul,conj_ofReal,starRingEnd_self_apply]
  ring

theorem quantum_charge [Fintype (SimpleClass (W t k))] :
    multiplicativeCentralCharge (P) = conj (t.anomaly k) := by
  have e := quantum_gauss t k
  have h := congrArg norm e
  rw [norm_mul,norm_real,Real.norm_of_nonneg (vacuumEntry_pos t k (O)).le,
    RCLike.norm_conj,anomaly_norm] at h
  rw [multiplicativeCentralCharge,div_eq_mul_inv,← e,← ofReal_inv,
    inv_eq_of_mul_eq_one_right h]

private theorem double_charge {X Y : Witt.Model ℂ} [Fintype (SimpleClass X.C)]
    {r : RibbonStructure X.C} (hr : PositiveRibbon r)
    {a : ℂ} (y : Witt.FermionicFour Y a) (e : 2 • Witt.classOf X = Witt.classOf Y) :
    multiplicativeCentralCharge r ^ 2 = a := by
  suffices ∀ V : Witt.Model ℂ, Witt.Product X X V →
      multiplicativeCentralCharge r ^ 2 = a from this _ (X.tensorProduct X)
  intro V p
  let := SimpleClass.fintype ℂ Y.C
  let := SimpleClass.fintype ℂ V.C
  obtain ⟨s,hs,es⟩ := y.ribbon
  have pu := pseudoUnitary_iff_positiveRibbon.mpr ⟨r,hr⟩
  obtain ⟨u,hu⟩ := pseudoUnitary_iff_positiveRibbon.mp (p.pseudoUnitary pu pu)
  rw [two_smul] at e
  rw [sq,← p.charge_mul hr hr hu,Witt.charge_eq_of_class_eq (p.add.symm.trans e) hu hs,es]

namespace TypeB
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "K" => 2*n+1

/-- Equation (6.23) in terms of the Ising generator of charge exp(πi/8). -/
theorem witt_square :
    2 • quantumClass (T) (K) = ((2*n+1)^2 : ℕ) • Witt.classOf Ising.model := by
  let := SimpleClass.fintype ℂ (W (T) (K))
  obtain ⟨i,h⟩ := in_ising_cycle hn
  obtain ⟨U,u,e⟩ := Fermionic.representatives i.val
  obtain ⟨V,v,f⟩ := Fermionic.representatives ((2*n+1)^2)
  have a := double_charge
    (X:=Witt.ofCategory ℂ (W (T) (K)) (quantumModel (T) (K)).nondegenerate)
    (quantumModel_positive (T) (K)) u (h.trans e.symm)
  rw [quantum_charge,anomaly_phase] at a
  exact (h.trans e.symm).trans (((Fermionic.charge_injective u v).mpr a.symm).trans f)

end TypeB
end CatLib.WZW
