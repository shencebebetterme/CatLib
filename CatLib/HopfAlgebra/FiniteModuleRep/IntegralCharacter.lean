/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:05:22 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.IntegralPairingRight
public import CatLib.HopfAlgebra.QuasiRep.Hopf
public import CatLib.HopfAlgebra.QuasiRep.CoincidentIntegrals
public import CatLib.HopfAlgebra.QuasiRep.IntegralLine
public import CatLib.TensorCategory.Distinguished.Basic

/-! # Distinguished characters of finite Hopf algebras over arbitrary fields
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra
open scoped RingTheory.LinearMap ModuleCat
local notation "C" => FiniteModuleRep k H

open IntegralPairing
local notation "𝜀" => Bialgebra.counitAlgHom k H
local notation "χ" => distinguishedCharacter k H
local notation "A" => ofCharacter (χ)
local notation "J" => FiniteModuleRep.unit k H

theorem finrank_rightIntegrals :
    Module.finrank k (rightIntegrals (𝜀)) = 1 := by
  let s := QuasiAntipode.ofHopfAlgebra k H
  have hs := QuasiAntipode.ofHopfAlgebra_bijective k H (finite_antipode_bijective k H)
  have e : s.pullbackCharacter (𝜀) = (𝜀) := by
    ext x
    exact counit_antipode x
  rw [← (s.integralEquiv (𝜀) hs).finrank_eq, e]
  exact finrank_leftIntegrals k H

theorem unimodular_iff_character :
    HasCoincidentIntegrals (𝜀) ↔ (χ) = (𝜀) :=
  hasCoincidentIntegrals_iff _ (finrank_leftIntegrals k H) (finrank_rightIntegrals k H)

attribute [local instance] CatLib.FiniteModuleRep.finiteRigid

local instance integralRep : FiniteTensorCategory k (FiniteModuleRep k H) :=
  finiteTensorCategory (finite_antipode_bijective k H)

/-- The line spanned by the right character of the left integral is
the distinguished simple object of the module category. -/
theorem distinguished_ofCharacter :
    IsDistinguishedObject (ofCharacter (distinguishedCharacter k H)) := by
  obtain ⟨D, hD⟩ := exists_distinguishedObject k (C)
  have rank := hD.finrank_hom k
  obtain ⟨sd, P, p, q, hp, hq⟩ := hD
  have := hq.epi
  have := hq.projective
  have pos : 0 < Module.finrank k (𝟙_ (C) ⟶ (Pᘁ : C)) := by
    rw [← rank]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨q, fun z => Simple.not_isZero D (IsZero.of_epi_eq_zero q z)⟩
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  obtain ⟨π, hπ⟩ := cover_integralCharacter hq (𝜀) (finrank_leftIntegrals k H) u hu
  exact ⟨inferInstance, P, p, π, hp, hπ⟩

theorem unimodular_iff :
    IsUnimodularCategory (FiniteModuleRep k H) ↔ HasCoincidentIntegrals (𝜀) := by
  rw [unimodular_iff_character]
  have hd : IsDistinguishedObject (ofCharacter (distinguishedCharacter k H)) := distinguished_ofCharacter k H
  constructor
  · intro h
    exact (ofCharacter_iso_iff _ _).mp (hd.nonempty_iso k h)
  · intro e
    rw [e] at hd
    exact hd

end CatLib.FiniteModuleRep
