/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:07:16 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.IntegralRank
public import CatLib.FusionCategory.Finiteness.RankCriterion
public import CatLib.TensorCategory.Ribbon.Hierarchy

/-! # Arithmetic criteria for finiteness of modular equivalence classes

For a family of complex modular categories of fixed rank, finiteness
up to ribbon equivalence is equivalent to a uniform bound on denominators
of the inverse global dimensions. A finite list of positive proper
`S`-unit solutions suffices. In the weakly integral case the elementary
dimension bound already gives the required finiteness.

See Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular categories*,
arXiv:1310.7050, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u w v

section Family
variable {n : ℕ} {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i)) (hm : ∀ i, (r i).IsModular ℂ)
    (e : ∀ i, Fin n ≃ SimpleClass (C i))

include hm e in
/-- Modular rank-finiteness follows from finiteness of the positive proper
solutions of the one rank-dependent `S`-unit equation. -/
theorem finite_modular_quotient_of_finite_rankSolutions (h : (rankSolutions n).Finite) :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) := by
  let ft (i : I) := Fintype.ofEquiv (Fin n) (e i)
  apply (finite_ribbon_quotient_iff_finite_tables ℂ e r).mpr
  apply (finite_tables_of_finite_rows h).subset
  rintro _ ⟨i,rfl⟩
  obtain ⟨v,hv,_,ht⟩ := modular_table_rank_solution (r i) (hm i) (e i)
  exact Set.mem_biUnion hv ht

include hm e in
set_option linter.unusedSectionVars false in
/-- At fixed rank, weakly integral modular categories admit finitely
many representatives up to linear ribbon equivalence. We keep the modularity
argument for compatibility with clients of the fixed-rank API. -/
theorem finite_weaklyIntegral_modular_family (hw : ∀ i, IsWeaklyIntegralFusion (C := C i) ℂ) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, RibbonStructure.EquivalentOver ℂ (r j) (r i) := by
  apply finite_weaklyIntegral_ribbon_family r (r := n) hw
  intro i
  exact le_of_eq ((Nat.card_congr (e i).symm).trans (Nat.card_fin n))

include hm e in
/-- Equivalence classes are counted with the braiding and the twist.
The representatives may be chosen from the original family. -/
theorem finite_weaklyIntegral_modular_quotient (hw : ∀ i, IsWeaklyIntegralFusion (C := C i) ℂ) :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) := by
  obtain ⟨T,hT⟩ := finite_weaklyIntegral_modular_family r hm e hw
  exact RibbonStructure.finite_quotient_of_representatives ℂ r T hT

variable [∀ i, Fintype (SimpleClass (C i))]

include hm e in
/-- The equivalence classes are finite exactly when a common power of
`rankConductor n` clears the denominators of every `1 / dim(Cᵢ)`. -/
theorem finite_modular_quotient_iff_uniform_exponent :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) ↔
      ∃ m : ℕ, ∀ i, IsIntegral ℤ ((rankConductor n : ℂ)^m * inverseRibbonDimension (r i)) :=
  (finite_ribbon_quotient_iff_finite_tables ℂ e r).trans
    (finite_modular_tables_iff_uniform_exponent r hm e)

include hm e in
/-- In a complex modular family of rank `n`, having finitely many
values of `1 / dim(C)` is equivalent to having finitely many ribbon classes. -/
theorem finite_modular_quotient_iff_finite_inverseRibbonDimension :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) ↔
      (Set.range fun i => inverseRibbonDimension (r i)).Finite :=
  (finite_ribbon_quotient_iff_finite_tables ℂ e r).trans
    (finite_modular_tables_iff_finite_inverseRibbonDimension r hm e)

end Family

/-- An actual complex modular category of rank `n`. The numbering witnesses
its rank and plays no role in the equivalence relation. -/
structure ModularRankModel (n : ℕ) where
  carrier : Type u
  [category : Category.{0} carrier]
  [modular : ModularFusionCategory ℂ carrier]
  numbering : Fin n ≃ SimpleClass carrier

attribute [instance] ModularRankModel.category ModularRankModel.modular

namespace ModularRankModel
variable {n : ℕ}

/-- The chosen twist and trace on the model. -/
abbrev twist (X : ModularRankModel n) : RibbonStructure X.carrier := X.modular.ribbon

/-- Ribbon equivalence ignores the auxiliary numbering of simple objects. -/
def ribbonSetoid (n : ℕ) : Setoid (ModularRankModel.{u} n) :=
  RibbonStructure.familySetoid ℂ (C := fun X => X.carrier) twist

/-- At fixed rank, finiteness of the positive proper `S`-unit solutions
implies finiteness of the quotient of all modular tensor categories. -/
theorem finite_of_rankSolutions (h : (rankSolutions n).Finite) :
    Finite (Quotient (ribbonSetoid.{u} n)) :=
  finite_modular_quotient_of_finite_rankSolutions (C := fun X : ModularRankModel.{u} n => X.carrier)
    twist (fun X => X.modular.modular) numbering h

/-- Form the inverse global dimension using the model's own finite numbering. -/
def inverseDimension (X : ModularRankModel n) : ℂ :=
  letI := Fintype.ofEquiv (Fin n) X.numbering
  inverseRibbonDimension X.twist

/-- The unrestricted rank-`n` assertion is equivalent to a uniform power
of the rank conductor clearing `1 / dim(C)` for all such categories. -/
theorem finite_iff_uniform_exponent (n : ℕ) :
    Finite (Quotient (ribbonSetoid.{u} n)) ↔
      ∃ m : ℕ, ∀ X : ModularRankModel.{u} n,
        IsIntegral ℤ ((rankConductor n : ℂ)^m * X.inverseDimension) := by
  let ft (X : ModularRankModel.{u} n) := Fintype.ofEquiv (Fin n) X.numbering
  exact finite_modular_quotient_iff_uniform_exponent
    (C := fun X : ModularRankModel.{u} n => X.carrier) twist (fun X => X.modular.modular) numbering

/-- Equivalently, only finitely many values of `1 / dim(C)` need occur. -/
theorem finite_iff_finite_inverseDimension (n : ℕ) :
    Finite (Quotient (ribbonSetoid.{u} n)) ↔
      (Set.range (inverseDimension (n := n) : ModularRankModel.{u} n → ℂ)).Finite := by
  let ft (X : ModularRankModel.{u} n) := Fintype.ofEquiv (Fin n) X.numbering
  exact finite_modular_quotient_iff_finite_inverseRibbonDimension
    (C := fun X : ModularRankModel.{u} n => X.carrier) twist (fun X => X.modular.modular) numbering

/-- The weakly integral subfamily of all rank-`n` complex modular categories. -/
abbrev WeaklyIntegral (n : ℕ) :=
  {X : ModularRankModel.{u} n // IsWeaklyIntegralFusion (C := X.carrier) ℂ}

/-- Equivalence classes of all weakly integral modular categories of rank
`n`, retaining the braiding and the twist, form a finite type. -/
theorem finite_weaklyIntegral (n : ℕ) :
    Finite (Quotient ((ribbonSetoid.{u} n).comap (Subtype.val : WeaklyIntegral.{u} n → _))) :=
  finite_weaklyIntegral_modular_quotient (C := fun X : WeaklyIntegral.{u} n => X.val.carrier)
    (fun X => X.val.twist) (fun X => X.val.modular.modular)
    (fun X => X.val.numbering) (fun X => X.property)

end ModularRankModel

end CatLib
