/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:54:29 +08:00
-/
import CatLib.CategoryTheory.Monoidal.SkeletalCocycleFunctor
import CatLib.CategoryTheory.Monoidal.AssociatorGaugeTorsor

open CategoryTheory MonoidalCategory CatLib CatLib.SkeletalCocycle
noncomputable section
universe u v w

section
variable {G : Type u} {H : Type v} {A : Type w} [Group G] [Group H] [CommGroup A]
    {ω : G → G → G → A} {η : H → H → H → A}
    (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η) (f : G →* H)

example : Skeletal (SkeletalCocycle ω hω) := skeletal hω

example (X : SkeletalCocycle ω hω) :
    (λ_ X).hom.scalar = (ω 1 1 X.degree)⁻¹ ∧ (ρ_ X).hom.scalar = ω X.degree 1 1 :=
  ⟨rfl, rfl⟩

example : (functor hω hη f).IsEquivalence ↔ Function.Bijective f :=
  isEquivalence_iff hω hη f

example (m : (functor hω hη f).Monoidal) :
    IsAssociatorGauge ω (fun a b c => η (f a) (f b) (f c)) (tensorator hω hη f m) :=
  tensorator_gauge hω hη f m

end

-- Check that the categorical classification feeds the cohomology torsors.
section
variable {G A : Type u} {H : Type v} [Group G] [Group H] [CommGroup A]
    {ω : G → G → G → A} {η : H → H → H → A}
    (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η) (f : G →* H)
    (j l : AssociatorGauge.Gauge ω (fun a b c => η (f a) (f b) (f c)))

example : MonoidalIso hω hη f (gaugeEquiv hω hη f j) (gaugeEquiv hω hη f l) ≃
    AssociatorGauge.Iso j.val l.val := isoEquiv hω hη f j l

example : Nonempty (MonoidalIso hω hη f (gaugeEquiv hω hη f j) (gaugeEquiv hω hη f l)) ↔
    AssociatorGauge.classOf j = AssociatorGauge.classOf l :=
  (isoEquiv hω hη f j l).nonempty_congr.trans (AssociatorGauge.classOf_eq_iff j l).symm
end

#check gaugeEquiv
#check isoEquiv
#check equivalent_iff
#print axioms SkeletalCocycle.monoidalCategory
#print axioms gaugeEquiv
#print axioms isoEquiv
#print axioms equivalent_iff
