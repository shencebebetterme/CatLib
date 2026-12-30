/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:38:04 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Root
public import CatLib.LinearAlgebra.PositiveEigenoperator
public import CatLib.CategoryTheory.Linear.FiniteEnd

/-! # Positive eigenmorphisms in C*-categories -/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Category DaggerCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
    {X : C}

/-- A positivity-improving endomorphism of the endomorphism space of
a nonzero object has a positive invertible eigenmorphism. -/
theorem perron [FiniteDimensional ℂ (X ⟶ X)] [Nontrivial (X ⟶ X)]
    (T : (X ⟶ X) →ₗ[ℂ] (X ⟶ X))
    (pos : ∀ f, Positive f → f ≠ 0 → Positive (T f) ∧ Mono (T f)) :
    ∃ (r : ℝ) (x : X ⟶ X), 0 < r ∧ Positive x ∧ IsIso x ∧ T x = (r : ℂ) • x ∧
      ∀ y, Positive y → y ≠ 0 → ∀ s : ℝ, T y = (s : ℂ) • y → s = r ∧
        ∃ c : ℝ, 0 < c ∧ y = (c : ℂ) • x := by
  let := endAlgebra X
  let := CStarAlgebra.spectralOrder (End X)
  let := CStarAlgebra.spectralOrderedRing (End X)
  let e : End X ≃ₗ[ℂ] (X ⟶ X) := End.linearEquiv
  let : FiniteDimensional ℂ (End X) := e.symm.finiteDimensional
  let : Nontrivial (End X) := e.symm.injective.nontrivial
  have positive_iff (x : End X) : 0 ≤ x ↔ Positive (e x) := by
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
    exact ⟨fun ⟨a,p⟩ => ⟨a.asHom,congrArg End.asHom p⟩,
      fun ⟨a,p⟩ => ⟨End.of a,End.ext p⟩⟩
  let L := e.symm.toLinearMap.comp (T.comp e.toLinearMap)
  have l (x : End X) : e (L x) = T (e x) := e.apply_symm_apply _
  have positive (x : End X) (h : 0 < x) : IsStrictlyPositive (L x) := by
    obtain ⟨p,i⟩ := pos (e x) ((positive_iff _).mp h.le) (e.map_ne_zero_iff.mpr h.ne')
    refine ⟨(positive_iff _).mpr (by rwa [l]),(isUnit_iff_isIso _).mpr ?_⟩
    change IsIso (e (L x))
    rw [l]
    exact isIso_of_mono_end ℂ _
  obtain ⟨r,x,hr,hx,d,u⟩ := PerronCone.eigenoperator L positive
  refine ⟨r,e x,hr,(positive_iff _).mp hx.nonneg,
    (isUnit_iff_isIso _).mp hx.isUnit,?_,?_⟩
  · rw [← l,d,map_smul]
  · intro y hy ny s t
    obtain ⟨z,rfl⟩ := e.surjective y
    have p := lt_of_le_of_ne ((positive_iff _).mpr hy) (e.map_ne_zero_iff.mp ny).symm
    obtain ⟨a,c,hc,eq⟩ := u z p s (e.injective (by rw [l,map_smul,t]))
    exact ⟨a,c,hc,by rw [eq,map_smul]⟩

end CatLib.CStarCategory
