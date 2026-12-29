/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:58:12 +08:00
-/
module

public import CatLib.Models.SlTwo.IsingGenerator
public import CatLib.Models.SlTwo.EvenModularity
public import CatLib.Classification.Modular.Pointed.TwoWitt
public import CatLib.FusionCategory.Witt.PointedProduct
public import CatLib.FusionCategory.Witt.ThreeFactors
import CatLib.Models.SlTwo.ExtremeWeight
import CatLib.FusionCategory.Grading.PointedCentralizer
import CatLib.FusionCategory.Grading.InvertibleCharacters
import CatLib.FusionCategory.Pointed.RankOne
import CatLib.Modular.PositiveInvertible

/-! # Odd-level SU(2) and the two semions

Split the even sector by its braided centralizer. The last simple is
invertible, so lies in this centralizer. Its self-crossing is its twist
and hence fixes the sign of the semion summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory FusionCenter Transitive Witt LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {k : ℕ} (odd : k % 2 = 1)

/-- The preferred adjoint model with its standard braiding. -/
abbrev evenWittModel : Model ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ (EvenPart k)
  exact ofCategory ℂ (EvenPart k)
    ((evenRibbon k).isModular_iff_isMugerNondegenerate.mp (even_modular odd))

def semionIndex (k : ℕ) : Fin 2 := if k % 4 = 1 then 0 else 1

include odd

theorem semion_twist : twist k (Fin.last k) = Two.coordinate (semionIndex k) := by
  rw [twist_last,semionIndex]
  split
  · change Complex.I ^ k = Complex.I
    conv_lhs => rw [show k = 4*(k/4)+1 by omega,pow_succ,pow_mul,Complex.I_pow_four,one_pow,one_mul]
  change Complex.I ^ k = -Complex.I
  conv_lhs => rw [show k = 4*(k/4)+3 by omega,pow_add,pow_mul,Complex.I_pow_four,one_pow,one_mul,
    pow_succ,Complex.I_sq,neg_one_mul]

/-- The pointed factor is the semion at levels 1 mod 4 and its reverse
at levels 3 mod 4. The formula includes level one. -/
theorem odd_witt :
    classOf (wittModel k) = classOf (evenWittModel odd) + Two.value (semionIndex k) := by
  let := SimpleClass.fintype ℂ (SU2 k)
  let X := evenWittModel odd
  let j : LinearBraidedEmbedding ℂ X.C (SU2 k) :=
    { F := (adjoint k).property.ι, ff := (adjoint k).property.fullyFaithfulι }
  let B := complementModel X (wittModel k) j
  let p : Product X B (wittModel k) := complementProduct X (wittModel k) j
  have d : fusionGlobalFPDim (C:=B.C) ℂ = 2 :=
    p.right_dimension (even_half (k:=k) (by omega))
  let t := labels k (Fin.last k)
  have dt : fusionFPDim ℂ t.rep = 1 := ((data k).fpDim _).trans (qdim_last k)
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ t (by rw [dt,one_pow])
  have central : braidedCentralizer (adjoint k).property t.rep := by
    rw [adjoint_property,(adjoint_pointed_centralizers (k:=ℂ) (wittModel k).nd).1]
    exact ((simple_and_pointedSubcategory_iff ℂ t.rep).mpr inv).2
  have m : p.G.essImage t.rep :=
    (p.centralizer _).mpr fun V => (central V.obj V.property).symm
  have s := (standard_positive k).self_braiding_eq_twist t dt
  rw [show twistScalar ℂ _ t = _ from (twistScalar_label k (Fin.last k)).trans (semion_twist odd)] at s
  let := inv.isEquivalence_tensorLeft
  let : Simple (t.rep ⊗ t.rep) := simple_obj (tensorLeft t.rep) t.rep
  let : p.G.Braided := p.brG
  let : p.G.Additive := p.addG
  let : p.G.Linear ℂ := p.linG
  exact p.add.symm.trans (congrArg (classOf X + ·)
    (Two.value_of_embedding (X:=B) (C:=(wittModel k).C) d p.G p.gg t.rep m _ s))

omit odd in
theorem witt_one :
    classOf (wittModel 1) = (WZW.Generation.primeLine ⟨2,Nat.prime_two⟩).val := by
  have u : classOf (evenWittModel (k:=1) (by decide)) = 0 := by
    apply zero_of_units
    apply (fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits ℂ).mp
    apply (fusionGlobalFPDim_eq_one_iff_rank_one ℂ).mpr
    exact (Nat.card_congr (evenLabels 1).symm).trans (Nat.card_fin _)
  rw [odd_witt (by decide),u,zero_add,Two.value_eq]
  rfl

end CatLib.SlTwo.SU2
