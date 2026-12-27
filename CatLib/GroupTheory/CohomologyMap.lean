/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:09:27 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCohomology
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! # Simultaneous changes of group and coefficients on cocycles -/

@[expose] public section
namespace CatLib
open CategoryTheory groupCohomology
set_option backward.isDefEq.respectTransparency false
universe u

/-- Compute the class of a cocycle after precomposing the group variables
and applying the coefficient morphism pointwise. -/
theorem cohomology_map_cycle {R G H : Type u} [CommRing R] [Group G] [Group H]
    {A : Rep R G} {B : Rep R H} (ι : H →* G) (φ : Rep.res ι A ⟶ B) {n : ℕ}
    {f : (Fin n → G) → A} {g : (Fin n → H) → B}
    (hf : inhomogeneousCochains.d A n f = 0) (hg : inhomogeneousCochains.d B n g = 0)
    (h : ∀ p, φ.hom (f (ι ∘ p)) = g p) :
    groupCohomology.map (A := A) ι φ n (π A n (cocyclesMk (A := A) f hf)) =
      π B n (cocyclesMk (A := B) g hg) := by
  rw [π_map_apply]
  apply congrArg (π B n)
  apply (ModuleCat.mono_iff_injective (iCocycles B n)).mp inferInstance
  let z := cocyclesMk (A := A) f hf
  have e := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (cochainsMap (A := A) ι φ) n) z
  change iCocycles B n (cocyclesMap ι φ n z) =
    (cochainsMap (A := A) ι φ).f n (iCocycles A n z) at e
  rw [e, iCocycles_mk]
  dsimp only [z]
  rw [iCocycles_mk]
  exact funext h

noncomputable section
variable {G H : Type u} [Group G] [Group H] {A : Type u} [CommGroup A]

/-- Restriction on cohomology with trivial multiplicative coefficients. -/
def scalarPullback (A : Type u) [CommGroup A] (f : H →* G) (n : ℕ) :
    groupCohomology (trivialAssociatorCoefficients G A) n →ₗ[ULift.{u} ℤ]
      groupCohomology (trivialAssociatorCoefficients H A) n :=
  (groupCohomology.map (A := trivialAssociatorCoefficients G A)
    (B := trivialAssociatorCoefficients H A) f (𝟙 _) n).hom

/-- Pullback on third cohomology precomposes a scalar associator with
the homomorphism in each argument. -/
theorem IsAssociatorCocycle.pullback_class {ω : G → G → G → A}
    (h : IsAssociatorCocycle ω) (f : H →* G) :
    scalarPullback A f 3 h.cohomologyClass = (h.comap f).cohomologyClass :=
  cohomology_map_cycle f _ (d₃_zero h) (d₃_zero (h.comap f)) (fun _ => rfl)

end
end CatLib
