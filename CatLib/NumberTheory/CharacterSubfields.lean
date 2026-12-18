/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:33:16 +08:00
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Algebra.Algebra.Pi

/-! # Quotients of algebras separated by characters

A finite family of field-valued characters separating points of an
Artinian algebra gives a decomposition of every quotient as a product
of subfields of that same field.
-/

@[expose] public section
noncomputable section
namespace CatLib.CharacterSubfields
open scoped Classical
variable {k K A B I : Type*} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [IsArtinianRing A]
    [CommRing B] [Algebra k B] [Fintype I]
    (f : A →ₐ[k] (I → K)) (sep : Function.Injective f)
    (q : A →ₐ[k] B) (sur : Function.Surjective q)

include sep in
theorem factor {L : Type*} [Field L] [Algebra k L]
    (g : A →ₐ[k] L) (hg : Function.Surjective g) : Nonempty (L →ₐ[k] K) := by
  let v (i : I) := (Pi.evalAlgHom k (fun _ : I => K) i).comp f
  have h : Finset.univ.inf (fun i => RingHom.ker (v i)) ≤ RingHom.ker g := by
    intro a ha
    have e : f a = 0 := by
      funext i
      exact RingHom.mem_ker.mp ((Finset.inf_le (f := fun i => RingHom.ker (v i))
        (Finset.mem_univ i)) ha)
    rw [sep (e.trans (map_zero f).symm)]
    exact Ideal.zero_mem _
  obtain ⟨i,_,le⟩ := (RingHom.ker_isPrime g).inf_le'.mp h
  have mx : (RingHom.ker (v i)).IsMaximal :=
    (IsArtinianRing.isPrime_iff_isMaximal _).mp (RingHom.ker_isPrime _)
  have eq := mx.eq_of_le (RingHom.ker_isPrime g).ne_top le
  let e := Ideal.quotientKerAlgEquivOfSurjective hg
  exact ⟨(Ideal.Quotient.liftₐ _ (v i) (fun x hx => RingHom.mem_ker.mp
    (show x ∈ RingHom.ker (v i) from eq.symm ▸ hx))).comp e.symm.toAlgHom⟩

include sep sur in
theorem decomposition :
    Finite (MaximalSpectrum B) ∧
    ∃ F : MaximalSpectrum B → IntermediateField k K,
      Nonempty (B ≃ₐ[k] ∀ i, F i) := by
  have : IsReduced A := isReduced_of_injective f sep
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_of_isReduced A
  have : IsSemisimpleRing B := q.toRingHom.isSemisimpleRing_of_surjective sur
  have : IsArtinianRing B := sur.isArtinianRing
  let : ∀ i : MaximalSpectrum B, Field (B ⧸ i.asIdeal) := fun i => Ideal.Quotient.field i.asIdeal
  have embeds (i : MaximalSpectrum B) : Nonempty ((B ⧸ i.asIdeal) →ₐ[k] K) :=
    factor f sep ((Ideal.Quotient.mkₐ k i.asIdeal).comp q)
      ((Ideal.Quotient.mk_surjective).comp sur)
  let v := fun i => (embeds i).some
  refine ⟨inferInstance, fun i => (v i).fieldRange, ⟨?_⟩⟩
  exact ((IsArtinianRing.equivPi B).restrictScalars k).trans
    (AlgEquiv.piCongrRight fun i => (v i).equivFieldRange)

end CatLib.CharacterSubfields
