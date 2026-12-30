/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:18:12 +08:00
-/
module

public import CatLib.GroupTheory.TwistedPullback
public import CatLib.TensorCategory.Extension.ThirdObstruction

/-! # Universal third obstruction for braided categorical actions

Restricting a comparison system gives the literal restriction of its
associativity defect. Every third obstruction is therefore a pullback
of the class of the identity homomorphism on braided autoequivalence
classes, with the conjugation action on tensor automorphisms of the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
universe u v

variable {k : Type*} [CommSemiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear k C]

namespace Representatives

variable {G H : Type*} [Group G] [Group H] {ρ : H →* BraidedAutEquivClass k C}

def restrict (R : Representatives ρ) (f : G →* H) : Representatives (ρ.comp f) where
  T a := R.T (f a)
  represents a := R.represents (f a)

namespace Comparisons
variable {R : Representatives ρ} (m : R.Comparisons) (f : G →* H)

def restrict : (R.restrict f).Comparisons where
  iso a b := m.atProduct (f a) (f b) (f (a*b)) (map_mul f a b).symm
  monoidal a b := inferInstanceAs
    (m.atProduct (f a) (f b) (f (a*b)) (map_mul f a b).symm).hom.IsMonoidal

theorem restrict_cmp (a b t : G) (h : a*b = t) (X : C) :
    (m.restrict f).cmp a b t h X =
      m.cmp (f a) (f b) (f t) ((map_mul f a b).symm.trans (congrArg f h)) X := by
  subst t
  exact (m.restrict f).cmp_rfl a b X

/-- Restriction preserves the defect before passage to cohomology. -/
theorem restrict_defect (a b c : G) :
    (m.restrict f).defect a b c = m.defect (f a) (f b) (f c) := by
  let t := a*(b*c)
  apply TensorIdentityAut.ext_of_equivalence (R.T (f t)).equiv
  intro X
  have h := (m.restrict f).defect_eq a b c rfl rfl (mul_assoc a b c) rfl X
  simp only [restrict_cmp] at h
  have j := m.defect_eq (f a) (f b) (f c) (map_mul f a b).symm (map_mul f b c).symm
    ((map_mul f (a*b) c).symm.trans (congrArg f (mul_assoc a b c))) (map_mul f a (b*c)).symm X
  have q := h.symm.trans j
  exact (cancel_epi _).mp ((cancel_epi _).mp q)

end Comparisons
end Representatives

variable {G H : Type (max u v)} [Group G] [Group H]

/-- Functoriality of the obstruction under any homomorphism of acting groups. -/
theorem obstruction₃_comp (ρ : H →* BraidedAutEquivClass k C) (f : G →* H) :
    obstruction₃ (ρ.comp f) =
      twistedPullback f (ρ := coefficients ρ) (σ := coefficients (ρ.comp f)) rfl 3
        (obstruction₃ ρ) := by
  let m := (representatives ρ).comparisons
  rw [obstruction₃_eq (m.restrict f),obstruction₃_eq m,
    IsTwistedThreeCocycle.pullback_class,IsTwistedThreeCocycle.cohomologyClass_eq_iff]
  exact ⟨fun _ _ => 1,fun _ _ _ => by simp [Representatives.Comparisons.restrict_defect]⟩

/-- The class on the full group of braided autoequivalence classes. -/
def thirdKInvariant (k : Type*) [CommSemiring k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] :
    groupCohomology (twistedCoefficients (coefficientAction k C)) 3 :=
  obstruction₃ (MonoidHom.id (BraidedAutEquivClass k C))

/-- Pulling back the universal class recovers the third obstruction. -/
theorem obstruction₃_eq_pullback (ρ : G →* BraidedAutEquivClass k C) :
    obstruction₃ ρ = twistedPullback ρ (ρ := coefficientAction k C)
      (σ := coefficients ρ) rfl 3 (thirdKInvariant k C) :=
  obstruction₃_comp (MonoidHom.id _) ρ

end CatLib.BraidedAutEquivClass
