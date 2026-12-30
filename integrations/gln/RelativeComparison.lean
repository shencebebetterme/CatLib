/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:47:24 +08:00
-/
import integrations.gln.FieldInduction
import integrations.gln.RelativeMatching

/-! # Independence of the two direct images in relative dimension one -/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
open GenericPurity
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 2600000

variable {A B k : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Field k] [Finite k] [Algebra k A] [Algebra k B] [IsScalarTower k A B]
    {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}

theorem Projection.images_on_open [Algebra.FiniteType k A] (P : Projection A B)
    (hp : (p : k) ≠ 0) (hl : (ℓ : k) ≠ 0) (tr : Algebra.trdeg A B = 1)
    {b : B} (nb : Nice k B b) : DirectImages k P b κ ι := by
  intro S V W _ _ _ _ _ _ ρ τ c d m
  have h := P.hyp (κ := κ) (ρ := pull ρ (P.group b).π)
    (c.comp (P.group b).continuous) hp nb tr m.left
  have h' := P.hyp (κ := ι) (ρ := pull τ (P.group b).π)
    (d.comp (P.group b).continuous) hl nb tr m.right
  have f := finite_cycles c h
  have f' := finite_cycles d h'
  have g := finite_classes (κ := κ) (ρ := ρ)
  have g' := finite_classes (κ := ι) (ρ := τ)
  obtain ⟨a,I⟩ := images c S h m.pure
  obtain ⟨a',J⟩ := images d S h' m.pure'
  have nz := mul_ne_zero I.nz J.nz
  refine ⟨f,f',g,g',a*a',nz,?_⟩
  have aeq := same_traces (κ := κ) (ι := ι) (ρ := pull ρ (P.group b).π)
    (ρ' := pull τ (P.group b).π) (c.comp (P.group b).continuous)
    (d.comp (P.group b).continuous) h.1 h'.1 nb m.toCompatible
  exact (I.shrink nz (dvd_mul_right _ _)).compare (J.shrink nz (dvd_mul_left _ _)) aeq

variable [Fact t.Prime] [CharP k t]

theorem lines (hp : p ≠ t) (hl : ℓ ≠ t) : Lines k κ ι := by
  intro I J _ _ _ _ tr P b nb
  have nz (s : ℕ) [Fact s.Prime] (hs : s ≠ t) : (s : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k t,(Fact.out : s.Prime).dvd_iff_eq (Fact.out : t.Prime).ne_one]
    exact hs
  exact P.images_on_open (nz p hp) (nz ℓ hl) tr ⟨nb,Affine.normal_open nb⟩

end Relative
end CatLib.Frobenius.Gln
