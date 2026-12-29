/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:31:15 +08:00
-/
module

public import CatLib.Classification.RankFive.RepD14.Realization
public import CatLib.Models.RepD14.Crossings
public import CatLib.FusionCategory.FSymbol.TwistOfSymbols
public import CatLib.FusionCategory.FSymbol.BraidingExt
public import CatLib.FusionCategory.Grothendieck.MarkedRibbonChoices
import Mathlib.Tactic.LinearCombination

/-! # Exact choices on a fixed dihedral category

Before dividing by tensor autoequivalences the ordinary tensor class
has seven braidings. The crossing eigenvalue in the second doublet
inside the square of the first is its first doublet twist. Changing
the doublet rotates the six nontrivial choices in two triples.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD14.Marking
open CategoryTheory TensorCategory FSymbol Symbols FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C)

theorem crossings [BraidedCategory C] :
    Q.presentation.basis.rSymbol 2 2 3 ^ 7 = 1 ∧ Q.presentation.basis.rSymbol =
      exchange (Q.presentation.basis.rSymbol 2 2 3) := by
  let P := Q.presentation
  have h := P.basis.rSymbol_hexagon
  have k := P.basis.rSymbolInv_hexagon
  rw [P.assoc,show (P.parameter : ℂ) = 1 from Q.untwisted] at h k
  exact form h k P.basis.isInverseBraiding (fun _ _ _ n => P.basis.rSymbol_eq_zero n)
    P.unital.rSymbol_left P.unital.rSymbol_right

/-- Read the eigenvalue on the doublet channel of the first doublet square. -/
def braidingParameter (b : BraidedCategory C) : Root := ⟨_,Q.crossings.1⟩

theorem braidingParameter_injective : Function.Injective Q.braidingParameter := by
  intro b c h
  have form' (d : BraidedCategory C) :
      Q.presentation.basis.crossings d = exchange (Q.braidingParameter d) := Q.crossings.2
  apply Q.presentation.basis.crossings_injective Q.presentation.generates
  rw [form',form',h]

private theorem scalar {x t u v : ℂ} (hx : x ^ 7 = 1) (nt : t ≠ 0) (nu : u ≠ 0)
    (a : u = x * x * (t * t)) (b : v = x ^ 4 * x ^ 4 * (u * u))
    (c : v = x ^ 2 * x ^ 2 * (t * u)) : x = t := by
  have nx : x ≠ 0 := root_ne_zero ⟨x,hx⟩
  have eq : t = x ^ 4 * u := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 4 nx) nu)
    linear_combination b - c
  have e : x = x ^ 7 * t := by
    apply mul_right_cancel₀ nt
    linear_combination x * eq + x ^ 5 * a
  rwa [hx,one_mul] at e

theorem braidingParameter_twist [b : BraidedCategory C] (r : RibbonStructure C) :
    (Q.braidingParameter b : ℂ) = twistScalar ℂ r (Q.indices 2) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let P := Q.presentation
  let t := r.toBraidingTwist
  have eq (a) : P.basis.twist t a = twistScalar ℂ r (Q.indices a) :=
    (twistScalar_of_iso r _ (eqToIso (Q.objects a).symm) (P.basis.twist_app P.generates t a)).symm
  rw [← eq]
  have a := P.basis.balanced_twist P.generates t 2 2 3 (by decide)
  have d := P.basis.balanced_twist P.generates t 3 3 4 (by decide)
  have c := P.basis.balanced_twist P.generates t 2 3 4 (by decide)
  have e : P.basis.rSymbol = exchange (Q.braidingParameter b) := Q.crossings.2
  rw [e] at a d c
  exact scalar (Q.braidingParameter b).property (P.basis.twist_ne_zero P.generates t 2)
    (P.basis.twist_ne_zero P.generates t 3) a d c

theorem twist_pow [b : BraidedCategory C] (r : RibbonStructure C) :
    twistScalar ℂ r (Q.indices 2) ^ 7 = 1 := by
  rw [← Q.braidingParameter_twist r]
  exact (Q.braidingParameter b).property

/-- Realize a specified marked twist on the original tensor category. -/
theorem braidingParameter_surjective (u : (Q.parameter : ℂ) = 1) :
    Function.Surjective Q.braidingParameter := by
  intro z
  obtain ⟨P,h⟩ := RankFive.RepD14.realizable z
  have same : Q.parameter = Marking.parameter P.identification :=
    Subtype.ext (u.trans (Marking.untwisted P.identification).symm)
  obtain ⟨⟨b,r⟩,_,_,tw⟩ := ((Q.based_iff_parameter P.identification).mpr same).ribbonChoices P.ribbon
  refine ⟨b,Subtype.ext ?_⟩
  exact (Q.braidingParameter_twist r).trans ((tw 2).trans h)

def braidings (u : (Q.parameter : ℂ) = 1) : BraidedCategory C ≃ Root :=
  Equiv.ofBijective Q.braidingParameter
    ⟨Q.braidingParameter_injective,Q.braidingParameter_surjective u⟩

theorem card_braidings :
    Nat.card (BraidedCategory C) = if (Q.parameter : ℂ) = 1 then 7 else 0 := by
  split_ifs with u
  · exact (Nat.card_congr (Q.braidings u)).trans (Complex.natCard_pow_eq 7 one_ne_zero)
  · let := not_nonempty_iff.mp (Q.braidable_iff.not.mpr u)
    exact Nat.card_of_isEmpty

include Q in
theorem exists_ribbon [BraidedCategory C] : Nonempty (RibbonStructure C) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨t,⟨E⟩⟩ := RankFive.RepD14.braided_model Q.table
  exact ⟨(RankFive.RepD14.action t).ribbon.pullback E.equiv.functor⟩

/-- Each actual braiding admits a unique ribbon refinement. -/
def forgetRibbon : RibbonChoices C ≃ BraidedCategory C := by
  let := RankFive.RepD14.support.unique_pivot Q.table
  letI : ∀ b : BraidedCategory C, letI := b; Unique (RibbonStructure C) :=
    fun b => letI := b; @uniqueOfSubsingleton _ (RibbonStructure.subsingleton_of_unique_pivot C)
      Q.exists_ribbon.some
  exact Equiv.sigmaUnique _ _

theorem card_ribbonChoices :
    Nat.card (RibbonChoices C) = if (Q.parameter : ℂ) = 1 then 7 else 0 :=
  (Nat.card_congr Q.forgetRibbon).trans Q.card_braidings

end CatLib.RepD14.Marking
