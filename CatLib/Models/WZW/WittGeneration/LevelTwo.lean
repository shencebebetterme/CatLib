/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:24:28 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Signature
public import CatLib.Models.WZW.SymplecticFour.Charge
public import CatLib.Models.WZW.A1Dimension
public import CatLib.Models.WZW.Fields.Characters
public import CatLib.Models.SlTwo.IsingGenerator
public import CatLib.FusionCategory.Witt.SpinCharge

/-! # Comparing the level-two Witt generator with the uniform quantum model -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Generation
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter DynkinType
set_option synthInstance.maxSize 4096
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

open SlTwo.SU2
abbrev rankOne : DynkinType := .A 1
local notation "T" => rankOne
local notation "R" => RibbonCategory.ribbon (C:=W (T) 2)

theorem twist_one (k : ℕ) (a : Weight (T) k) :
    a.twist = SlTwo.twist k (Weight.equivA1 k a) := by
  apply smul_left_injective ℂ (id_nonzero (A1.line k a))
  exact (A1.twist_casimir k a).symm.trans (A1.twist_line k a)

theorem gauss_one (k : ℕ) [Fintype (SimpleClass (W (T) k))]
    [Fintype (SimpleClass (SlTwo.SU2 k))] :
    ribbonGaussSum (RibbonCategory.ribbon (C:=W (T) k)) =
      ribbonGaussSum (RibbonCategory.ribbon (C:=SlTwo.SU2 k)) := by
  rw [standard_gauss,← Equiv.sum_comp (Weight.equivA1 k),ribbonGaussSum,
    ← Equiv.sum_comp (quantumModel (T) k).labels]
  apply Finset.sum_congr rfl
  intro i _
  have d : ribbonSimpleDimension (RibbonCategory.ribbon (C:=W (T) k))
      ((quantumModel (T) k).labels i) = (i.qdim : ℂ) := quantumModel_qdim (T) k i
  rw [Model.twistScalar_eq,twist_one,d,Weight.qdim_A1]

theorem global_one (k : ℕ) :
    fusionGlobalFPDim (C:=W (T) k) ℂ = fusionGlobalFPDim (C:=SlTwo.SU2 k) ℂ := by
  refine (fusionGlobalFPDim_numbering ℂ (quantumModel (T) k).labels).trans
    (Eq.trans ?_ (fusionGlobalFPDim_numbering ℂ ((Weight.equivA1 k).trans (labels k))).symm)
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (· ^ 2)
  refine (quantumModel_fpDim i).trans (i.qdim_A1.trans (Complex.ofReal_injective ?_))
  exact (Transitive.weight_dim k (Weight.equivA1 k i)).symm.trans (standard_positive k _)

theorem quantum_two :
    quantumClass (T) 2 = 3 • Witt.classOf Ising.model := by
  let := SimpleClass.fintype ℂ (W (T) 2)
  let := SimpleClass.fintype ℂ (SlTwo.SU2 2)
  have d : fusionGlobalFPDim (C:=SlTwo.SU2 2) ℂ = 4 := by
    rw [← even_half (k:=2) (by decide),Fermionic.level_two]
    norm_num
  have e : multiplicativeCentralCharge (R) =
      multiplicativeCentralCharge (RibbonCategory.ribbon (C:=SlTwo.SU2 2)) := by
    exact congrArg (fun z : ℂ => z / (‖z‖:ℂ)) (gauss_one 2)
  obtain ⟨V,v,f⟩ := Fermionic.representatives 3
  have h := Witt.fermionicFour_of_primitive
    (X:=Witt.ofCategory ℂ (W (T) 2) (quantumModel (T) 2).nondegenerate)
    (quantumModel_positive (T) 2) (e.trans charge_two)
    (Ising.ζ_primitive.pow_of_coprime 3 (by decide)) ((global_one 2).trans d)
  exact (h.class_eq v).trans f

end CatLib.WZW.Generation
