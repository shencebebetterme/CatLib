/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:41:23 +08:00
-/
module

public import CatLib.GroupTheory.SoftCohomology

/-! # Restriction of ordinary and soft third cohomology classes -/
@[expose] public section
noncomputable section
namespace CatLib
open Multiplicative
universe u
variable {A B C D : Type u} [CommGroup A] [CommGroup B] [CommGroup C] [CommGroup D]
  {ω η : B → B → B → D}

theorem IsSoft.comap (h : IsSoft ω) (f : A →* B) :
    IsSoft (fun a b c => ω (f a) (f b) (f c)) := by
  intro a
  obtain ⟨s,r⟩ := h (f a)
  exact ⟨fun x => s (f x),fun x y => by
    simpa only [doubleTheta,map_mul,rightConjugation_of_commute (mul_comm a _),
      rightConjugation_of_commute (mul_comm (f a) _)]
      using r (f x) (f y)⟩

namespace ScalarH3

theorem comap_congr (f : A →* B) (h : IsAssociatorCocycle ω)
    (g : IsAssociatorCocycle η) (e : h.cohomologyClass = g.cohomologyClass) :
    (h.comap f).cohomologyClass = (g.comap f).cohomologyClass := by
  obtain ⟨j,t⟩ := (h.cohomologyClass_eq_iff g).mp e
  exact ((h.comap f).cohomologyClass_eq_iff _).mpr
    ⟨fun x y => j (f x) (f y),fun x y z => by
      simpa only [associatorCoboundary,map_mul] using t (f x) (f y) (f z)⟩

def pullValue (f : A →* B) (x : ScalarH3 B D) : ScalarH3 A D :=
  ofAdd ((exists_associatorCocycle_of_class x.toAdd).choose_spec.choose.comap f).cohomologyClass

theorem pullValue_eq (f : A →* B) (h : IsAssociatorCocycle ω) :
    pullValue f (ofAdd h.cohomologyClass) = ofAdd (h.comap f).cohomologyClass :=
  congrArg ofAdd (comap_congr f _ h
    (exists_associatorCocycle_of_class h.cohomologyClass).choose_spec.choose_spec)

def precomp (f : A →* B) : ScalarH3 B D →* ScalarH3 A D :=
  MonoidHom.mk' (pullValue f) (by
    intro x y
    obtain ⟨ω,h,p⟩ := exists_associatorCocycle_of_class x.toAdd
    obtain ⟨η,g,q⟩ := exists_associatorCocycle_of_class y.toAdd
    change pullValue f (ofAdd (x.toAdd + y.toAdd)) =
      pullValue f (ofAdd x.toAdd) * pullValue f (ofAdd y.toAdd)
    rw [← p,← q,← h.cohomologyClass_mul_pair g,pullValue_eq,pullValue_eq,pullValue_eq]
    exact congrArg ofAdd ((h.comap f).cohomologyClass_mul_pair (g.comap f)))

variable [RootableBy D ℕ]

def softMap (f : A →* B) : soft B D →* soft A D :=
  ((precomp f).comp (soft B D).subtype).codRestrict _ (by
    rintro ⟨x,hx⟩
    change pullValue f x ∈ soft A D
    obtain ⟨ω,h,p⟩ := exists_associatorCocycle_of_class x.toAdd
    have e : ofAdd h.cohomologyClass = x := congrArg ofAdd p
    rw [← e] at hx ⊢
    rw [pullValue_eq,mem_soft]
    exact ((mem_soft h).mp hx).comap f)

theorem softMap_eq (f : A →* B) {x : soft B D} (h : IsAssociatorCocycle ω)
    (e : x.val = ofAdd h.cohomologyClass) :
    (softMap f x).val = ofAdd (h.comap f).cohomologyClass := by
  change pullValue f x.val = _
  rw [e,pullValue_eq]

end ScalarH3
end CatLib
