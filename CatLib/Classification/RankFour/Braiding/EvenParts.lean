/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:08:01 +08:00
-/
module

public import CatLib.Classification.RankFour.Braiding.ExchangeTwist
public import CatLib.Classification.RankFour.Braiding.Positive
public import CatLib.Classification.RankFour.Braiding.OcticTrace
public import CatLib.Modular.SelfCrossing

/-!
# The S′ and 2D2 even parts admit no braiding

For S′ duality forces the exchanged labels to have the same twist.
For 2D2 the dimension is `2 + √5`, and the traces of the two crossings
on the noninvertible channels violate the ribbon trace identity.
-/

@[expose] public section
namespace CatLib.RankFour.Model
open CategoryTheory MonoidalCategory FusionCenter QuarticPrimitive FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem twoDTwo_trace {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (e : Fin 4 ≃ SimpleClass C) (h : categoryTable ℂ e = evenPart2D2.table)
    (r : RibbonStructure C) (hr : PositiveRibbon r) : False := by
  let := Fintype.ofEquiv _ e
  let t := twistScalar ℂ r
  have sq : t (e 2)^2 = -1 := Exchange.twoDTwo.twist_square e h r hr rfl
  have neg : t (e 3) = -t (e 2) := Exchange.twoDTwo.opposite_twists e h r hr
  have one : t (e 0) = 1 := by
    rw [(evenPart2D2.table_laws.simple_labels ℂ e h).1]
    exact twistScalar_vacuum r
  let A (i : Fin 4) := LinearMap.trace ℂ _ (channelCrossing ℂ r (e 2) (e i))
  have zero : A 1 = 0 := by
    have empty : Module.finrank ℂ ((e 1).rep ⟶ (e 2).rep ⊗ (e 2).rep) = 0 := by
      change categoryTable ℂ e 2 2 1 = 0
      rw [h]
      rfl
    let : Subsingleton ((e 1).rep ⟶ (e 2).rep ⊗ (e 2).rep) := Module.finrank_zero_iff.mp empty
    have z : channelCrossing ℂ r (e 2) (e 1) = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    simp [A,z]
  have ch (i : Fin 4) : ∃ (u : ℂ) (a : ℤ), u^2 = t (e i) ∧ A i = a * u := by
    obtain ⟨u,eq⟩ := IsAlgClosed.exists_pow_nat_eq (t (e i)) (by decide : 0 < 2)
    have nz : u ≠ 0 := fun g => (Vafa.twistUnit ℂ r (e i)).ne_zero
      (by change t (e i) = 0; rw [←eq,g,zero_pow (by decide : 2 ≠ 0)])
    obtain ⟨a,ea⟩ := channelCrossing_trace ℂ r (e 2) (e i) eq nz
    exact ⟨u,a,eq,ea.symm⟩
  obtain ⟨a,ha⟩ := channelCrossing_trace ℂ r (e 2) (e 0)
    (show (1:ℂ)^2 = t (e 0) by rw [one,one_pow]) one_ne_zero
  have vac : A 0 = (a:ℂ) := by rw [mul_one] at ha; exact ha.symm
  obtain ⟨u,b,hu,hb⟩ := ch 2
  obtain ⟨v,c,hv,hc⟩ := ch 3
  have tr : t (e 2)^2 * (dim e 2:ℂ) =
      ∑ i : Fin 4, (dim e i:ℂ) * A i := by
    have s := twist_sq_dimension ℂ r (e 2)
    rw [← e.sum_comp] at s
    have eq (i : Fin 4) : ribbonSimpleDimensionOver ℂ r (e i) = (dim e i:ℂ) := hr (e i)
    simp only [eq] at s
    exact s
  obtain ⟨d0,_,d3,quad⟩ := Exchange.twoDTwo.dims e h
  have lo := (Exchange.twoDTwo.dim_bounds e h).1
  norm_num at lo quad
  rw [Fin.sum_univ_four,d0,d3,Complex.ofReal_one,vac,zero,hb,hc,sq,neg_one_mul,
    one_mul,mul_zero,add_zero] at tr
  exact Exchange.octic_trace_obstruction lo quad sq hu (hv.trans neg) a b c tr

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (e : Fin 4 ≃ SimpleClass C)

/-- The even part S′ has no braided realization. -/
theorem evenPartSPrime_no_braiding (h : categoryTable ℂ e = evenPartSPrime.table) :
    IsEmpty (BraidedCategory C) := by
  constructor
  intro b
  obtain ⟨P,pos⟩ := positive_realization_of_braiding .evenPartSPrime e h (by decide)
  let := BraidedFusionCategory.ofExisting ℂ P.C
  exact Exchange.sPrime.not_dual_pair P.toRealization.labels P.toRealization.table_eq
    P.ribbon pos rfl

/-- The 2D2 table has no braided realization. -/
theorem evenPart2D2_no_braiding (h : categoryTable ℂ e = evenPart2D2.table) :
    IsEmpty (BraidedCategory C) := by
  constructor
  intro b
  obtain ⟨P,pos⟩ := positive_realization_of_braiding .evenPart2D2 e h (by decide)
  let := BraidedFusionCategory.ofExisting ℂ P.C
  exact twoDTwo_trace P.toRealization.labels P.toRealization.table_eq P.ribbon pos

end CatLib.RankFour.Model
