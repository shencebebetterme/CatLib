/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:47:31 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.Phase
public import CatLib.Classification.RankFour.RepD10.Recognition
public import CatLib.Modular.ReverseRibbonData

/-! # The twist criterion for the order-ten dihedral rule

The two doublets have inverse fifth roots as their twists. Equivalence
preserving the braiding, or the full ribbon structure, is detected by
one of these twists up to inversion. In particular reversing all
crossings preserves the class.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open CategoryTheory MonoidalCategory FusionCenter TensorCategory LowRankPointed
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1250000
local notation "T" => RankFour.Model.repD10.table

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    {e : Fin 4 ≃ SimpleClass C} {f : Fin 4 ≃ SimpleClass D}
    (h : categoryTable ℂ e = T) (k : categoryTable ℂ f = T)
    [BraidedCategory C] [BraidedCategory D]

private theorem doublet_scalar (r : RibbonStructure C) (a : Five) (ha : a ≠ 1) :
    twistScalar ℂ r (e 2) = (root ((table (parameter h)).q a) : ℂ) ∨
      twistScalar ℂ r (e 3) = (root ((table (parameter h)).q a) : ℂ) := by
  let t := parameter h
  let E := (comparison h).some.symm
  let := simple_doublet t a ha
  let i := SimpleClass.of (doublet t a)
  let j := SimpleClass.mapEquivalence E.equiv.functor i
  have d : fusionFPDim ℂ j.rep = 2 := by
    rw [fusionFPDim_iso ℂ (SimpleClass.mapRepIso E.equiv.functor i),
      fusionFPDim_map ℂ E.equiv.functor (fun X Y => (Functor.Monoidal.μIso _ X Y).symm)
        (Functor.Monoidal.εIso _).symm,fusionFPDim_iso ℂ (SimpleClass.repOfIso _),
      doublet_dimension]
  have loc : j = e 2 ∨ j = e 3 := by
    obtain ⟨b,hb⟩ := e.surjective j
    rw [← hb,fpDim h] at d
    have z : dimensions b = 2 := by exact_mod_cast d
    rw [← hb,e.injective.eq_iff,e.injective.eq_iff]
    exact (show ∀ m : Fin 4, dimensions m = 2 → m = 2 ∨ m = 3 by decide +kernel) b z
  let := unique_pivot (model_table t).choose_spec
  have val : twistScalar ℂ r j = (root ((table t).q a) : ℂ) :=
    (twistScalar_map_equivalence (ribbon t) r E.equiv
      ((ribbon t).map_of_unique_pivot r E.equiv.functor) i).trans
      (twistScalar_of_iso (ribbon t) i (SimpleClass.repOfIso _) (twist_doublet t a))
  rcases loc with u|u
  · exact .inl (by rw [← u]; exact val)
  · exact .inr (by rw [← u]; exact val)

theorem twist_trivial (r : RibbonStructure C) (z : parameter h = 0) (i : SimpleClass C) :
    twistScalar ℂ r i = 1 := by
  let := unique_pivot h
  obtain ⟨E⟩ := (braided_iff_parameter h 0).mpr z
  rw [← twistScalar_map_equivalence r (ribbon 0) E.equiv (r.map_of_unique_pivot _ _)]
  let j := SimpleClass.mapEquivalence E.equiv.functor i
  obtain ⟨a,ha⟩ := (action 0).spin_of_scalar j.rep (id_nonzero _)
    (twistScalar_smul_id ℂ (ribbon 0) j).symm
  rw [zero_form] at ha
  exact ha.symm

/-- Read both twists without fixing the order of the degree orbits. -/
theorem doublet_twists (r : RibbonStructure C) :
    let z := phase (parameter h)
    (twistScalar ℂ r (e 2) = z ∧ twistScalar ℂ r (e 3) = z⁻¹) ∨
      (twistScalar ℂ r (e 3) = z ∧ twistScalar ℂ r (e 2) = z⁻¹) := by
  by_cases z : parameter h = 0
  · simp [twist_trivial h r z,z]
  have ne : phase (parameter h) ≠ (phase (parameter h))⁻¹ :=
    fun u => z ((phase_eq_inv _ _).mp u).1
  have x := doublet_scalar h r (Cyclic.gen 5) (by decide +kernel)
  have y := doublet_scalar h r (Cyclic.gen 5 ^ 2) (by decide +kernel)
  rw [phase_inverse] at y
  rcases x with a|a <;> rcases y with b|b
  · exact (ne (a.symm.trans b)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  · exact (ne (a.symm.trans b)).elim

theorem has_phase (r : RibbonStructure C) : HasPhase (parameter h) (twistScalar ℂ r (e 2)) :=
  (doublet_twists h r).imp And.left And.right

include h

theorem twist_inv (r : RibbonStructure C) : twistScalar ℂ r (e 3) = (twistScalar ℂ r (e 2))⁻¹ := by
  rcases doublet_twists h r with u|u <;> rw [u.1,u.2]
  exact (inv_inv _).symm

theorem twist_pow (r : RibbonStructure C) : twistScalar ℂ r (e 2) ^ 5 = 1 := (has_phase h r).fifth

/-- The twist is trivial on both invertibles. -/
theorem twist_invertible (r : RibbonStructure C) (i : SimpleClass C)
    (hi : IsTensorInvertible i.rep) : twistScalar ℂ r i = 1 := by
  let := BraidedFusionCategory.ofExisting ℂ C
  have c : Centralizes i.rep (e 2).rep := transparent h hi _ trivial
  obtain ⟨j⟩ := fixes h i hi
  have s := twistScalar_of_iso r (e 2) j.symm
    (scalarTwist_tensor r c (twistScalar_smul_id ℂ r i).symm (twistScalar_smul_id ℂ r _).symm)
  exact mul_right_cancel₀ (Vafa.twistUnit ℂ r (e 2)).ne_zero (s.symm.trans (one_mul _).symm)

section Comparison
include k

theorem braided_iff_twist (r : RibbonStructure C) (s : RibbonStructure D) :
    IsBraidedEquivalent ℂ C D ↔ twistScalar ℂ r (e 2) = twistScalar ℂ s (f 2) ∨
      twistScalar ℂ r (e 2) = (twistScalar ℂ s (f 2))⁻¹ :=
  (braided_iff h k).trans ((has_phase h r).eq_iff (has_phase k s))

theorem ribbon_iff_twist (r : RibbonStructure C) (s : RibbonStructure D) :
    IsRibbonEquivalent ℂ r.θ s.θ ↔ twistScalar ℂ r (e 2) = twistScalar ℂ s (f 2) ∨
      twistScalar ℂ r (e 2) = (twistScalar ℂ s (f 2))⁻¹ :=
  (ribbon_iff h k r s).trans ((has_phase h r).eq_iff (has_phase k s))

end Comparison

theorem braided_reverse :
    @IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ _ (reverseBraiding C) := by
  obtain ⟨r⟩ := exists_ribbon h
  apply (@braided_iff_twist C C _ _ _ _ e e h h _ (reverseBraiding C) r r.reverse).mpr
  exact .inr (by rw [reverseRibbon_twist_over,inv_inv])

end CatLib.RankFour.RepD10
