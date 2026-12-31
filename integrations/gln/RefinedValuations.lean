/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:10:05 +08:00
-/
import CatLib.FusionCategory.Frobenius.CompositeValuation
import integrations.gln.ResidueArcs

/-! # Refining a valuation at a point of a divisor

Composition with a valuation on the residue field preserves inertia.
If the residue of the ground field comes from a prescribed subfield,
it suffices to have finite residue on that subfield.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
namespace Valuations

variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
variable (W : ValuationSubring Ω) (V : ValuationSubring (ResidueField W))

export ValuedDescent (refineAt finer refineAt_mem)

def onResidue : refineAt W V →+* V :=
  ((residue W).comp ((refineAt W V).inclusion W (finer W V))).codRestrict V
    (fun x => (refineAt_mem W V ⟨x.val,finer W V x.property⟩).mp x.property)

theorem local_onResidue : IsLocalHom (onResidue W V) := by
  constructor
  intro x h
  let u : W := ⟨x.val,finer W V x.property⟩
  have s : IsUnit (residue W u) := h.map V.subtype
  have i : IsUnit u := (notMem_maximalIdeal.mp fun he =>
    s.ne_zero ((residue_eq_zero_iff _).mpr he))
  obtain ⟨v,hv⟩ := i.exists_right_inv
  have e : residue W v = (residue W u)⁻¹ := eq_inv_of_mul_eq_one_right
    (by rw [← map_mul,hv,map_one])
  obtain ⟨y,hy⟩ := h.exists_right_inv
  have t : residue W v ∈ V := by
    rw [e,← eq_inv_of_mul_eq_one_right
      (show residue W u * y.val = 1 from congrArg Subtype.val hy)]
    exact y.property
  exact .of_mul_eq_one ⟨v.val,(refineAt_mem W V v).mpr t⟩
    (Subtype.ext (congrArg (fun t : W => t.val) hv))

def nextResidue : ResidueField (refineAt W V) →+* ResidueField V :=
  letI := local_onResidue W V
  ResidueField.map (onResidue W V)


theorem finite_refinement (f : K →+* Ω) (i : L →+* ResidueField W)
    (U : ValuationSubring L) [Finite (ResidueField U)] (h : ∀ a, i a ∈ V ↔ a ∈ U)
    (cover : ∀ x : K, ∀ hx : f x ∈ W, ∃ a : L, i a = residue W ⟨f x,hx⟩) :
    Finite (ResidueField ((refineAt W V).comap f)) := by
  let T := (refineAt W V).comap f
  let r := (nextResidue W V).comp (residueMap f T (refineAt W V) (fun _ => Iff.rfl))
  let s := residueMap i U V h
  suffices Set.range r ⊆ Set.range s from
    (Set.finite_range_iff r.injective).mp ((Set.finite_range s).subset this)
  rintro _ ⟨x,rfl⟩
  obtain ⟨b,rfl⟩ := residue_surjective x
  obtain ⟨a,e⟩ := cover b (finer W V b.property)
  have m : a ∈ U := (h _).mp (by rw [e]; exact
    (refineAt_mem W V ⟨_,finer W V b.property⟩).mp b.property)
  exact ⟨residue U ⟨a,m⟩,congrArg (residue V) (Subtype.ext e)⟩

theorem retains_inertia (g : Ω ≃+* Ω)
    (a : ∀ x, g x ∈ W ↔ x ∈ W) (b : ∀ x ∈ W, W.valuation (g x - x) < 1) :
    (∀ x, g x ∈ refineAt W V ↔ x ∈ refineAt W V) ∧
      ∀ x ∈ refineAt W V, (refineAt W V).valuation (g x - x) < 1 := by
  refine ⟨fun x => ?_,fun x hx => lt_mono (finer W V) (b x (finer W V hx))⟩
  by_cases hx : x ∈ W
  · have eq : residue W ⟨g x,(a x).mpr hx⟩ = residue W ⟨x,hx⟩ := by
      rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
      exact b x hx
    exact (refineAt_mem W V ⟨g x,(a x).mpr hx⟩).trans
      ((congrArg (· ∈ V) eq).to_iff.trans (refineAt_mem W V ⟨x,hx⟩).symm)
  exact iff_of_false (fun h => hx ((a x).mp (finer W V h))) (fun h => hx (finer W V h))

end Valuations
end CatLib.Frobenius.Gln
