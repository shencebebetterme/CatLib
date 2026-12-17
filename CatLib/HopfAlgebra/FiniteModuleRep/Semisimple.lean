/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:18:23 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.RestrictionExact
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Ideal

/-! # Detecting semisimplicity on finite-dimensional representations

In a semisimple category every endomorphism has a generalized inverse.
For the regular representation these are generalized inverses in the
algebra. Consequently the Jacobson radical vanishes, which suffices for
an Artinian algebra. The algebra may live in a larger universe than k.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

/-- Splitting the image inclusion and the quotient onto the image gives
a generalized inverse of any morphism in a semisimple abelian category. -/
theorem exists_generalizedInverse_of_semisimple {C : Type*} [Category* C] [Abelian C]
    (ss : ∀ Z : C, IsFiniteSemisimple Z) {X Y : C} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  have proj (Z : C) : Projective Z := projective_of_semisimple ss Z
  have ex : (ShortComplex.mk _ _ (cokernel.condition (image.ι f))).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  let r := ex.splittingOfProjective.r
  have hr : image.ι f ≫ r = 𝟙 _ := ex.splittingOfProjective.f_r
  let s := Projective.factorThru (𝟙 _) (factorThruImage f)
  have hs : s ≫ factorThruImage f = 𝟙 _ := Projective.factorThru_comp _ _
  refine ⟨r ≫ s, ?_⟩
  calc
    _ = (factorThruImage f ≫ image.ι f) ≫ (r ≫ s) ≫ (factorThruImage f ≫ image.ι f) := by
      rw [image.fac]
    _ = f := by
      simp only [Category.assoc, reassoc_of% hr, reassoc_of% hs]
      exact image.fac f

namespace FiniteModuleRep
universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
    (ss : ∀ X : FiniteModuleRep k H, IsFiniteSemisimple X)

include ss in
/-- A generalized inverse to right multiplication on the regular representation
is itself right multiplication, giving the corresponding ring equation. -/
theorem exists_generalizedInverse (a : H) : ∃ b : H, a * b * a = a := by
  obtain ⟨X, x, hx⟩ := exists_bijective_eval k H
  let f : X ⟶ X := fromRegularEval hx (X.eval x a)
  have hf (c : H) : f.hom.hom (X.eval x c) = X.eval x (c * a) := by
    unfold f
    rw [fromRegularEval_apply]
    simp
  obtain ⟨g, hg⟩ := exists_generalizedInverse_of_semisimple ss f
  obtain ⟨b, hb⟩ := hx.surjective (g.hom.hom x)
  have eq := congrArg (fun t : X ⟶ X => t.hom.hom (X.eval x 1)) hg
  change f.hom.hom (g.hom.hom (f.hom.hom (X.eval x 1))) = f.hom.hom (X.eval x 1) at eq
  have hg' : g.hom.hom (X.eval x a) = X.eval x (a * b) := by
    change g.hom.hom (X.ρ a x) = _
    rw [g.comm, ← hb]
    simp
  rw [hf, one_mul, hg', hf] at eq
  exact ⟨b, hx.injective eq⟩

include ss in
/-- Semisimplicity of the finite representation category detects the ring
condition, with no restriction on the characteristic or algebraic closure. -/
theorem isSemisimpleRing_of_semisimple : IsSemisimpleRing H := by
  let : IsArtinianRing H := IsArtinianRing.of_finite k H
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  refine eq_bot_iff.mpr fun a ha => ?_
  obtain ⟨b, hb⟩ := exists_generalizedInverse k H ss a
  have hm : -(a * b) ∈ Ideal.jacobson (⊥ : Ideal H) := by
    rw [Ideal.jacobson_bot]
    exact (Ring.jacobson H).neg_mem ((Ring.jacobson H).mul_mem_right b ha)
  obtain ⟨s, hs⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson _ hm
  rw [Ideal.mem_bot, sub_eq_zero] at hs
  have zero : (-(a * b) + 1) * a = 0 := by rw [add_mul, neg_mul, one_mul, hb, neg_add_cancel]
  rw [Ideal.mem_bot, ← one_mul a, ← hs, mul_assoc, zero, mul_zero]

end FiniteModuleRep
end CatLib
