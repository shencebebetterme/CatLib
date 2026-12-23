/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:16:41 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Pointed.Primary
public import CatLib.NumberTheory.TorsionCongruence

/-! # Pointed Gauss sums in square dimension prime to three -/

@[expose] public section
noncomputable section
namespace CatLib.Signature.Pointed
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

variable {X : Model ℂ} [Fintype (SimpleClass X.C)] {r : RibbonStructure X.C}
open AbelianThreeCocycle

theorem eighth_charge (pt : IsPointedTensorCategory (C := X.C)) (hr : PositiveRibbon r)
    {d : ℕ} (hd : d.Coprime 3) (dim : fusionGlobalFPDim (C := X.C) ℂ = (d:ℝ)^2) :
    multiplicativeCentralCharge r ^ 8 = 1 := by
  let := PointedFusionCategory.ofExisting ℂ X.C pt
  obtain ⟨G,gp,fin,v,⟨E⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence ℂ X.C
  let := Fintype.ofFinite G
  let := GradedVec.twistedBraiding v.property
  let q := diagonal G ℂˣ v
  let Y (x : G) : X.C := E.equiv.functor.obj (GradedVec.line ℂ x)
  let M : Marking q.val Y := ⟨v,fun _ => rfl,E,fun _ => ⟨Iso.refl _⟩⟩
  have card : Fintype.card G = d^2 := Nat.cast_injective (R := ℝ) <|
    (TwistedGradedVec.globalFPDim (assoc v)).symm.trans
      ((fusionGlobalFPDim_equivalence ℂ E.equiv).trans (dim.trans (Nat.cast_pow _ _).symm))
  have cop : (Nat.card G).Coprime 3 := by rw [Nat.card_eq_fintype_card,card]; exact hd.pow_left 2
  refine TorsionCongruence.eighth cop (fun i => (q.val i : ℂ))
    (fun i => by rw [quadratic_pow,Units.val_pow_eq_pow_val]) (fun i => ?_)
    (Nat.prime_three.coprime_iff_not_dvd.mp hd.symm)
    (centralCharge_torsion r (r.isModular_iff_isMugerNondegenerate.mpr X.nd))
    (marked_gauss (X:=X) pt hr dim M)
  apply IsIntegral.of_pow (Nat.mul_pos (Fintype.card_pos (α:=G)) (Fintype.card_pos (α:=G)))
  rw [← Units.val_pow_eq_pow_val,← quadratic_pow,pow_card_eq_one,quadratic_one,Units.val_one]
  exact isIntegral_one

theorem Presents.eighth {x : unitary} {n : ℕ} (h : Presents x.val ((2^n)^2)) :
    phase x ^ 8 = 1 := by
  obtain ⟨X,e,pt,dim⟩ := h
  let := SimpleClass.fintype ℂ X.C
  obtain ⟨r,hr⟩ := integral_positive (X:=X) (integral_of_pointed ℂ pt)
  rw [phase,charge_eq hr e]
  exact eighth_charge (X:=X) pt hr ((show Nat.Coprime 2 3 by decide).pow_left n)
    (dim.trans (Nat.cast_pow ..))

end CatLib.Signature.Pointed
