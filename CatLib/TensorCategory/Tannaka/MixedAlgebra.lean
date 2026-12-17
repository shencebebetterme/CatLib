/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:37:23 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedMultiplication
public import CatLib.TensorCategory.Tannaka.MixedCoefficients

/-! # The nonzero algebra of mixed coefficients

The mixed coend of two strong monoidal functors carries a unital algebra
structure. Left exactness and faithfulness imply the unit cannot vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient.Mixed
open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  (F G : C ⥤ ModuleCat.{u} k) [F.Monoidal] [G.Monoidal] [HasColimit (mixedDual F G)]

scoped instance instOne : One (Mixed F G) :=
  ⟨mixedCoeff F G (𝟙_ C) ((ε F).hom (1 : k)) (η G).hom⟩

theorem one_eq : (1 : Mixed F G) =
    mixedCoeff F G (𝟙_ C) ((ε F).hom (1 : k)) (η G).hom := rfl

variable [EssentiallySmall.{u} C] [HasFiniteLimits C] [PreservesFiniteLimits F]

/-- The mixed algebra has multiplication induced by the tensor comparison
and unit given by the two unit comparisons. -/
scoped instance ring : Ring (Mixed F G) where
  left_distrib a b c := map_add (multiplication F G a) b c
  right_distrib a b c := map_add ((multiplication F G).flip c) a b
  mul_zero a := map_zero (multiplication F G a)
  zero_mul a := map_zero ((multiplication F G).flip a)
  mul_assoc a b c := by
    obtain ⟨X,x,φ,rfl⟩ := exists_coeff F G a
    obtain ⟨Y,y,ψ,rfl⟩ := exists_coeff F G b
    obtain ⟨Z,z,χ,rfl⟩ := exists_coeff F G c
    simp only [coeff_mul, tensorVector_apply, ← tensorForm_assoc, ← tensorVector_assoc,
      mixedCoeff_map]
  one_mul a := by
    obtain ⟨X,x,φ,rfl⟩ := exists_coeff F G a
    rw [one_eq, coeff_mul, tensorVector_apply, ← tensorForm_leftUnitor, ← mixedCoeff_map,
      tensorVector_leftUnitor, one_smul]
  mul_one a := by
    obtain ⟨X,x,φ,rfl⟩ := exists_coeff F G a
    rw [one_eq, coeff_mul, tensorVector_apply, ← tensorForm_rightUnitor, ← mixedCoeff_map,
      tensorVector_rightUnitor, one_smul]

scoped instance algebra : Algebra k (Mixed F G) :=
  Algebra.ofModule (fun r x y => map_smul ((multiplication F G).flip y) r x)
    (fun r x y => map_smul (multiplication F G x) r y)

variable [Preadditive C] [F.Additive] [G.Additive]

/-- Vanishing of the unit coefficient would give a morphism on which F
is nonzero and G vanishes. -/
theorem nontrivial [G.Faithful] : Nontrivial (Mixed F G) := by
  refine ⟨⟨1,0,fun hz => ?_⟩⟩
  rw [one_eq] at hz
  obtain ⟨Z,z,f,hf,hg⟩ := mixedCoeff_vanish F G _ _ _ hz
  have zf : f = 0 := by
    apply G.map_injective
    rw [G.map_zero]
    apply (cancel_mono (η G)).mp
    rw [zero_comp]
    exact ModuleCat.hom_ext hg
  rw [zf,F.map_zero] at hf
  have h := (Functor.Monoidal.εIso F).toLinearEquiv.injective
  exact zero_ne_one (h ((map_zero _).trans hf))

variable [Linear k C] [F.Linear k] [G.Linear k]

/-- The universal family of matrix coefficients on the mixed algebra. -/
def coefficients : Tannaka.MixedCoefficients F G (Mixed F G) where
  coeff := mixedPairing F G
  natural f x φ := mixedCoeff_map F G f x φ
  mul := by
    intro X Y x y φ ψ
    change mixedCoeff F G _ x φ * mixedCoeff F G _ y ψ = _
    rw [coeff_mul, tensorForm_eq]
    rfl
  induction := by
    intro P one _ a
    obtain ⟨X,x,φ,rfl⟩ := exists_coeff F G a
    exact one X x φ

end CatLib.MatrixCoefficient.Mixed
