/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:49:03 +08:00
-/
module

public import CatLib.FusionCategory.Center.CyclotomicRepresentationTrace
public import CatLib.FusionCategory.Sphericalization.CharacterCodegrees
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # Cyclotomic traces for complex fusion categories

Forgetting a lift in the sphericalization surjects on integral Grothendieck
rings. Thus its spherical trace theorem applies to every representation
downstairs, including the one-dimensional Frobenius–Perron representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory FusionCenter BalancedCover
open scoped Classical IntermediateField
attribute [local instance] monoidal abelian coverRigid forgetMonoidal coverMonoidalPreadditive coverFusion coverFusionCategory
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every virtual class lifts integrally, since every simple has a positive lift. -/
theorem forgetGrothendieckRing_surjective : Function.Surjective (forgetGrothendieckRing C) := by
  intro x
  let b := simpleBasis (C := C) ℂ
  refine ⟨∑ i : SimpleClass C, b.repr x i • GrothendieckRing.of (positive C i), ?_⟩
  simp only [map_sum,map_zsmul,forgetGrothendieckRing_of]
  exact (show ∑ i, b.repr x i • GrothendieckRing.of i.rep = x by
    simpa only [b,simpleBasis_apply] using b.sum_repr x)

/-- EGNO 9.3.11 over the complex numbers. This applies to every
finite-dimensional representation and every virtual class. -/
theorem representation_traces_cyclotomic {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : GrothendieckRing C →+* Module.End ℂ V) :
    ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∀ x, LinearMap.trace ℂ V (ρ x) ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  obtain ⟨n,ζ,pos,prim,tr⟩ := spherical_representation_traces_cyclotomic
    (coverPivotal C) (coverPivotal_spherical C) (ρ.comp (forgetGrothendieckRing C))
  refine ⟨n,ζ,pos,prim,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := forgetGrothendieckRing_surjective C x
  exact tr y

/-- Every one-dimensional character takes all its values in a single
cyclotomic integer ring. -/
theorem character_values_cyclotomic (χ : GrothendieckRing C →+* ℂ) :
    ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∀ x, χ x ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
  let ρ := (algebraMap ℂ (Module.End ℂ ℂ)).comp χ
  obtain ⟨n,ζ,pos,prim,tr⟩ := representation_traces_cyclotomic C ρ
  refine ⟨n,ζ,pos,prim,fun x => ?_⟩
  simpa only [ρ,RingHom.comp_apply,Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.trace_one,
    Module.finrank_self,Nat.cast_one,smul_eq_mul,mul_one] using tr x

/-- The one-dimensional field-of-definition clause of EGNO 9.3.13 over ℂ,
with an actual representation over the cyclotomic field. -/
theorem character_defined_over_cyclotomic (χ : GrothendieckRing C →+* ℂ) :
    ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∃ χ₀ : GrothendieckRing C →+* ℚ⟮ζ⟯, ∀ x, (χ₀ x : ℂ) = χ x := by
  obtain ⟨n,ζ,pos,prim,mem⟩ := character_values_cyclotomic C χ
  have sub : Algebra.adjoin ℤ ({ζ} : Set ℂ) ≤ ℚ⟮ζ⟯.toSubalgebra.restrictScalars ℤ := by
    apply Algebra.adjoin_le
    rintro _ ⟨rfl⟩
    exact IntermediateField.mem_adjoin_simple_self ℚ ζ
  exact ⟨n,ζ,pos,prim,χ.codRestrict ℚ⟮ζ⟯.toSubring (fun x => sub (mem x)),fun _ => rfl⟩

/-- EGNO 9.3.14 over ℂ with a single root of unity for all objects. -/
theorem fusionFPDim_cyclotomic :
    ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∀ X : C, (fusionFPDim ℂ X : ℂ) ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
  obtain ⟨n,ζ,pos,prim,mem⟩ := character_values_cyclotomic C (Complex.ofRealHom.comp (fusionFPCharacter ℂ))
  refine ⟨n,ζ,pos,prim,fun X => ?_⟩
  have h := mem (GrothendieckRing.of X)
  change ((fusionFPCharacter ℂ (GrothendieckRing.of X) : ℝ) : ℂ) ∈ _ at h
  rwa [fusionFPCharacter_of] at h

end CatLib.IntrinsicSphericalization
