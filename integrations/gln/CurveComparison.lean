/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:57:15 +08:00
-/
import integrations.gln.TraceFormula
import AnabelianGeometry.Foundations.LFunctions.ProductFormula.KroneckerEigenvalues
import CatLib.FusionCategory.Frobenius.AlternatingRoots

/-! # Independence of the virtual spectrum of a punctured curve

Compare two systems using only traces of Frobenius powers on the open
curve. The comparison is insensitive to the dimensions of the vector
spaces and lets one recover either cohomology spectrum if the other is
known.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory
open Module
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace AffineCurve

variable {A M V W : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ t : ℕ} [Fact ℓ.Prime] [Fact p.Prime] [Fact t.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl t}
  {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
  {i : M →* A} (C : AffineCurve i p)

/-- Equality on powers of arithmetic Frobenius at the places of the curve. -/
def Matches (ρ : Representation ℂ A V) (τ : Representation ℂ A W) : Prop :=
  ∀ s : ClosureValuationSubring C.K, IsPlaceOff C.Z s →
    ∀ g, FrobAt g s → ∀ n : ℕ, 0 < n →
      character ρ (C.map g ^ n) = character τ (C.map g ^ n)

theorem frobAt (hp : ℓ ≠ p) (s : ClosureValuationSubring C.K) (hs : s ≠ ⊤) :
    FrobAt (fr p ⊤ s) s ∧ 0 < dg p ⊤ s := by
  let := Fintype.ofFinite C.k
  obtain ⟨r,_,hr⟩ := FiniteField.card C.k p
  have hB : IsFunctionFieldCharPrimeToEll ℓ p C.k C.K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩
  obtain ⟨b,hb⟩ := KroneckerEigenvalues.p0 ℓ p C.k C.K hB r
    (Nat.card_eq_fintype_card.trans hr)
  obtain ⟨v,he⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := C.k) hs
  obtain ⟨_,d,e⟩ := (hb v).2 _ he.symm
  have hf := (KroneckerEigenvalues.lo hB (H := ⊤) isOpen_univ hs).2
  exact ⟨(e _).mpr (d ▸ hf),hf.1⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem points_equal (hp : ℓ ≠ p) (h : C.Matches ρ τ) {m : ℕ} (hm : 0 < m) :
    C.pointSum (fun g => character ρ g⁻¹) m =
      C.pointSum (fun g => character τ g⁻¹) m := by
  apply finsum_congr
  intro o
  apply finsum_congr
  rintro ⟨ho,hd⟩
  obtain ⟨hg,pos⟩ := C.frobAt hp o.out ho.1
  have n := Nat.div_pos (Nat.le_of_dvd hm hd) pos
  simp only [map_pow,map_inv,← inv_pow,inv_inv,h o.out ho _ hg _ n]

variable [T2Space M] [CompactSpace M] [T2Space A] [IsTopologicalGroup A]
  (N : NormalInclusion i)

omit [T2Space M] [CompactSpace M] [T2Space A] [IsTopologicalGroup A] in
include C N in
theorem finite_first (hp : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ)
    (e : FiniteCoefficients κ ρ) : FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ i)) := by
  have := (cocycleTrace_holds ℓ p C.k C.K
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩ ⊤ C.Z _ (C.dualMatrix κ ρ)
    isOpen_univ C.few C.puncture (C.adic c e)).1
  have := Module.Finite.of_injective (C.liftMap κ ρ N) (C.lift_injective κ ρ N)
  exact Module.Finite.of_surjective (adicCocycles.mkClass _ _) adicCocycles.onto

def h0 (π : Representation ℂ A V) (F : C.Constants) := (N.coefficients π).h0 (C.map F.lift)

def h1 (c : PlaceContinuous κ.toRingHom ρ) (F : C.Constants) :=
  (N.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp N.continuous) (C.map F.lift)

theorem comparison (hp : ℓ ≠ p) (ht : t ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    (d : PlaceContinuous ι.toRingHom τ) (f : FiniteCoefficients ι τ)
    (h : C.Matches ρ τ) (F : C.Constants)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ i))]
    [FiniteDimensional ℂ (adicH1 ι.toRingHom (pull τ i))] :
    (C.h0 N ρ F).charpoly.roots + (C.h1 N d F).charpoly.roots =
    (C.h0 N τ F).charpoly.roots + (C.h1 N c F).charpoly.roots := by
  apply alternating_roots
  · exact (Group.isUnit (C.map F.lift)).map (N.coefficients ρ).h0
  · exact (Group.isUnit (C.map F.lift)).map
      ((N.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp N.continuous))
  · exact (Group.isUnit (C.map F.lift)).map (N.coefficients τ).h0
  · exact (Group.isUnit (C.map F.lift)).map
      ((N.coefficients τ).h1 (κ := ι.toRingHom) (d.comp N.continuous))
  intro n hn
  have H := C.points_equal hp h (Nat.mul_pos F.pos hn)
  rw [C.power_trace hp N c e F n hn,C.power_trace ht N d f F n hn] at H
  have nz : (F.r : ℂ) * ((p : ℂ) ^ F.r) ^ n ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt F.pos))
      (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)))
  exact mul_left_cancel₀ nz H

end AffineCurve
end CatLib.Frobenius.Gln
