/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:18:36 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Integrals
public import CatLib.HopfAlgebra.QuasiRep.CharacterCover

/-! # The distinguished character is the distinguished object (EGNO 6.5.5)

The projective cover of the distinguished object contains the tensor unit.
Since the unit acts through the counit, the integral character is the simple
top of the same cover.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FiniteModuleRep
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {H : Type v} [Field k] [IsAlgClosed k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] {Q : QuasiBialgebra k H}

namespace QuasiBialgebra.IsQuasiHopf
variable (h : Q.IsQuasiHopf)

/-- The distinguished character acts by right multiplication on the left integral line. -/
def distinguishedCharacter : H →ₐ[k] k :=
  integralCharacter Q.counit h.finrank_leftIntegrals

/-- The defining equation of EGNO's distinguished character holds for every left integral. -/
theorem mul_eq_distinguishedCharacter_smul (I : H) (hI : I ∈ leftIntegrals Q.counit) (x : H) :
    I * x = h.distinguishedCharacter x • I :=
  mul_eq_integralCharacter_smul Q.counit h.finrank_leftIntegrals I hI x

end QuasiBialgebra.IsQuasiHopf

namespace QuasiAntipode
variable (s : QuasiAntipode Q) (hS : Function.Bijective s.S)

/-- EGNO 6.5.5. The representation carried by the distinguished character
is the simple top of the dual of the projective cover of the unit. -/
theorem isDistinguishedObject_ofCharacter :
    letI := s.finiteTensorCategory hS
    IsDistinguishedObject (ofCharacter
      (QuasiBialgebra.IsQuasiHopf.distinguishedCharacter (Q := Q) ⟨s, hS⟩)) := by
  let := s.finiteTensorCategory hS
  have h : Q.IsQuasiHopf := ⟨s, hS⟩
  obtain ⟨D, hD⟩ := exists_distinguishedObject k (FiniteModuleRep k H)
  have rank := hD.finrank_hom k
  obtain ⟨sd, P, p, q, hp, hq⟩ := hD
  have := hq.epi
  have := hq.projective
  have pos : 0 < Module.finrank k (𝟙_ (FiniteModuleRep k H) ⟶ (Pᘁ : FiniteModuleRep k H)) := by
    rw [← rank]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨q, fun z => Simple.not_isZero D (Limits.IsZero.of_epi_eq_zero q z)⟩
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  obtain ⟨π, hπ⟩ := cover_integralCharacter hq Q.counit h.finrank_leftIntegrals u hu
  exact ⟨inferInstance, P, p, π, hp, hπ⟩

/-- Equivalently, every choice of distinguished object is isomorphic to the
line on which H acts by the distinguished character. -/
theorem iso_of_isDistinguishedObject (D : FiniteModuleRep k H) :
    letI := s.finiteTensorCategory hS
    IsDistinguishedObject D → Nonempty (D ≅ ofCharacter
      (QuasiBialgebra.IsQuasiHopf.distinguishedCharacter (Q := Q) ⟨s, hS⟩)) := by
  let := s.finiteTensorCategory hS
  intro hD
  exact hD.nonempty_iso k (s.isDistinguishedObject_ofCharacter hS)

end QuasiAntipode
end CatLib
