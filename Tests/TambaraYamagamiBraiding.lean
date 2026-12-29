/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:15:45 +08:00
-/
import CatLib.Models.Ising.ExchangeParameters
import CatLib.Models.TambaraYamagami.CyclicClasses
import CatLib.Models.TambaraYamagami.Klein.Center

/-! # Actual exchanges and equivalence classes for Tambara–Yamagami rules -/

open CategoryTheory CatLib CatLib.TambaraYamagami CatLib.FusionTable
open CatLib.TambaraYamagami.CatalogRow CatLib.TensorCategory
open CatLib.Bicharacter
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

section Arbitrary
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {C D : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C]
    [CategoryTheory.Category D] [FusionCategory ℂ D]
    (e : Label A ≃ SimpleClass C)
    (hm : ∀ a b c, fusionMultiplicity ℂ (e a).rep (e b).rep (e c).rep = fusion a b c)

include e hm in
example : Nonempty (BraidedCategory C) ↔ ∀ a : A, a+a=0 :=
  TambaraYamagami.braidable_iff e hm

include e hm in
example : Nat.card (RibbonChoices C) = if ∀ a : A, a+a=0 then Fintype.card A * 4 else 0 :=
  TambaraYamagami.card_ribbonChoices e hm

variable (P : NormalBasis A C) (Q : NormalBasis A D)

example (x : BraidingParameter P.χ P.τ) :
    ∃! b : BraidedCategory C, P.basis.crossings b = x.exchange :=
  P.existsUnique_braiding x

example (h : ∀ a : A, a+a=0) (q : Refinements P.χ) :
    Nonempty (A × ℤˣ ≃ BraidedCategory C) :=
  ⟨(BraidingParameter.byShift h q).trans P.braidingEquiv.symm⟩

example : IsTensorEquivalent ℂ C D ↔ Nonempty (ParameterIso P.χ P.τ Q.χ Q.τ) :=
  P.tensor_iff Q

variable [BraidedCategory C] [BraidedCategory D]

example (s : TwistSign) :
    ∃! r : RibbonStructure C, P.basis.twist r.toBraidingTwist = P.parameter.twistTable s :=
  P.existsUnique_ribbon s

example (r : RibbonStructure C) (s : RibbonStructure D) :
    RibbonStructure.EquivalentOver ℂ r s ↔ Nonempty (BraidingIso P.parameter Q.parameter) ∧
      P.ribbonEquiv r = Q.ribbonEquiv s :=
  P.ribbon_iff Q r s

example (a : A) :
    braidedCentralizer (⊤ : ObjectProperty C) (P.basis.X (.grp a)) ↔ P.χ a a = 1 :=
  P.group_transparent_iff a

include P in
example (h : 2 < Fintype.card A) : ¬ IsMugerNondegenerate C := P.degenerate h

end Arbitrary

section IsingSpecialization
variable {C : Type*} [CategoryTheory.Category C] [BraidedFusionCategory ℂ C]
    (Q : Ising.Marking C) (P : NormalBasis (ZMod 2) C)

example : P.τ = cyclicTau 2 Q.sign := Q.normalization P

example : P.parameter.α = ((Q.sign : ℤ) : ℂ) / (Q.charge : ℂ) := Q.exchangeRoot P

example : (P.parameter.q.val 1 : ℂ) = -(Q.charge : ℂ) ^ 4 := Q.refinementValue P

example (r : RibbonStructure C) :
    FusionCenter.PositiveRibbon r ↔ (P.ribbonEquiv r).val = ((Q.sign : ℤ) : ℂ) :=
  Q.positive_iff_sign P r

example (p : BraidingParameter P.χ P.τ) :
    ((Q.exchangeCharges P p).val : ℂ) = ((Q.sign : ℤ) : ℂ) / p.α :=
  Q.exchangeCharges_val P p

end IsingSpecialization

local notation "T₃" => RankFour.Model.table_laws RankFour.Model.tambaraYamagamiC3
local notation "T₄" => RankFive.table_laws RankFive.Model.tyC4
local notation "K" => RankFive.table_laws RankFive.Model.tyKlein
local notation "U" => BraidedRealization.forgetBraiding ℂ K
local notation "V" => RibbonRealization.forgetRibbon ℂ K

example : Nat.card (TensorClass T₃) = 4 ∧ Nat.card (BraidedClass T₃) = 0 ∧
    Nat.card (RibbonClass T₃) = 0 := cyclicThree_card_classes

example : Nat.card (TensorClass T₄) = 4 ∧ Nat.card (BraidedClass T₄) = 0 ∧
    Nat.card (RibbonClass T₄) = 0 := cyclicFour_card_classes

example (P : Realization ℂ T₃) :
    ∃! t : (ZMod 3)ˣ × ℤˣ,
      IsTensorEquivalent ℂ P.C (cyclicThreeRow.tensorModel (Cyclic.data t)).C :=
  Cyclic.existsUnique_tensor cyclicThreeRow P (by decide)

example (P : Realization ℂ T₄) : IsEmpty (BraidedCategory P.C) :=
  cyclicFour_no_braiding P

example (P : Realization ℂ K) :
    Nat.card (BraidedCategory P.C) = 8 ∧ Nat.card (RibbonChoices P.C) = 16 :=
  ⟨kleinFour_card_braidings P,kleinFour_card_ribbonChoices P⟩

example : Nat.card (TensorClass K) = 4 ∧ Nat.card (BraidedClass K) = 20 ∧
    Nat.card (RibbonClass K) = 40 := Klein.card_classes

example (x : TensorClass K) :
    Nat.card {p : BraidedClass K // (U) p = x} =
      if (Klein.tensorClasses x).1 = .hyperbolic then 4 else 6 :=
  Klein.card_braided_fiber x

example (x : TensorClass K) :
    Nat.card {r : RibbonClass K // (U) ((V) r) = x} =
      if (Klein.tensorClasses x).1 = .hyperbolic then 8 else 12 :=
  Klein.card_ribbon_tensor_fiber x

example (x : BraidedClass K) : Nat.card {r : RibbonClass K // (V) r = x} = 2 :=
  Klein.card_ribbon_fiber x

example (P : BraidedRealization ℂ K) :
    ∃! p, IsBraidedEquivalent ℂ P.C (Klein.braidedModel p).C :=
  Klein.existsUnique_braided P

example (P : RibbonRealization ℂ K) :
    ∃! r, IsRibbonEquivalent ℂ P.ribbon.θ (Klein.ribbonModel r).ribbon.θ :=
  Klein.existsUnique_ribbon P

example (s : Klein.Shape) (ε δ η : ℤˣ) :
    let p := Klein.ribbonSigns (((s,ε),δ),η)
    Klein.ribbonClasses (Quotient.mk _ (Klein.ribbonModel p)) = p :=
  Klein.ribbonClasses_model _

example (δ : ℤˣ) :
    ∀ X Y : (Klein.braidedModel (Klein.braidedSigns ((.Hplus,1),δ))).C, Centralizes X Y :=
  (Klein.symmetric_iff _).mpr (.inl rfl)

example : Nat.card {x : BraidedClass K // Klein.SymmetricPair (Klein.braidedClasses x).1} = 4 :=
  Klein.card_symmetric

example : IsEmpty (RibbonRealization.Modular K) := Klein.no_modular

#print axioms CatLib.TambaraYamagami.NormalBasis.existsUnique_braiding
#print axioms CatLib.TambaraYamagami.NormalBasis.ribbon_iff
#print axioms CatLib.TambaraYamagami.Klein.card_classes
#print axioms CatLib.TambaraYamagami.Klein.card_ribbon_tensor_fiber
#print axioms CatLib.TambaraYamagami.Klein.card_symmetric
#print axioms CatLib.Ising.Marking.exchangeCharges_val
#print axioms CatLib.Ising.Marking.positive_iff_sign
