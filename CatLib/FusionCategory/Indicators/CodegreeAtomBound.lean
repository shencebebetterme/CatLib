/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:40:33 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedPartialCharacters
public import CatLib.FusionCategory.Grothendieck.TableCharacter
public import CatLib.FusionCategory.Indicators.SquaredTwistMeasure
public import CatLib.FusionCategory.Indicators.CubicMultiplicity
public import CatLib.FusionCategory.Sphericalization.SelfDual

/-! # The third invariant multiplicity and the codegree mass of twist one -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.CharacterProjector
open CatLib.SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- A rank-independent lower bound for the weight of twist one. Central induction
contributes the square reciprocal codegree of every member of a character family. -/
theorem codegree_atom_mass {ι : Type*} [Fintype ι] (p : PivotalStructure C)
    (hs : p.IsSpherical) (sd : SelfDualSimples C) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (χ : ι → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ) :
    (∑ a, (σ (((codegree (χ a))⁻¹)^2)).re) ≤
      ∑ b : SimpleClass (Center C),
        if twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b=1 then (σ (centerWeight p b)).re else 0 := by
  classical
  obtain ⟨b,ev⟩ := InducedUnit.constituents_of_selfDual_characters p hs sd χ inj
  let r := ribbonCenterOfSpherical ℂ p hs
  let F (j : SimpleClass (Center C)) := if twistScalar ℂ r j=1 then (σ (centerWeight p j)).re else 0
  let B := b.trans (Function.Embedding.subtype (fun j => j ∈ inducedUnitSupport (C:=C)))
  have evalB (i) : F (B i)=(σ (((codegree (χ i))⁻¹)^2)).re := by
    have twist := inducedUnitSupport_twist p r (centerBraidingTwist_induced p) (b i).1 (b i).2
    change (if twistScalar ℂ r (b i).1=1 then _ else _) = _
    rw [ite_eq_left twist]
    change (σ ((pivotalDimension ℂ p (b i).1.rep.1 / _) ^ 2)).re=_
    rw [ev]
    rw [div_right_comm,div_self (sphericalGlobalDimension_ne_zero p hs),one_div]
  have pos (j) : 0≤F j := by
    dsimp [F]
    split_ifs
    · exact (centerMeasure_properties p hs).2.1 σ j |>.1
    · exact le_rfl
  calc
    _ = ∑ i, F (B i) := by simp only [evalB]
    _ = ∑ j ∈ Finset.univ.map B, F j := (Finset.sum_map _ B F).symm
    _ ≤ ∑ j,F j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => pos j)

end CatLib.FusionCenter
