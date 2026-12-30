/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:32:30 +08:00
-/
import integrations.gln.RelativeFixed

/-! # The relative trace identities for a field projection -/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
open GenericPurity
open Module Matrix
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 45000
open PushforwardCocycleRestriction PushforwardTraceFormula
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
local notation "L₀" => FractionFieldClosure A
local notation "Ω" => FractionFieldClosure B
local notation "Γ₀" => FractionFieldGaloisGroup A
local notation "Γ" => FractionFieldGaloisGroup B
variable {V k : Type} [Field k] [Finite k] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "E₀" => PadicAlgCl ℓ
local notation "I₀" => Fin (finrank ℂ V)

namespace Projection

variable {P : Projection A B} {b : B}
    {ρ : Representation ℂ (P.group b).Total V}
    (c : PlaceContinuous κ.toRingHom ρ)

local notation "Q₀" => P.group b
local notation "π₀" => RelativeGroup.π (P.group b)
local notation "H₀" => MonoidHom.ker P.q
local notation "J₀" => ChartInertia b P.e ⊤ ⊤
local notation "j₀" => MonoidHom.comp
  (Subgroup.subtype (RelativeGroup.B (P.group b) (G0 A))) (RelativeGroup.i (P.group b) (G0 A))
local notation "Z₀" => adicCocycles κ.toRingHom (External.Companion.pull ρ j₀)
local notation "H¹₀" => adicH1 κ.toRingHom (External.Companion.pull ρ j₀)

instance compact_kernel (P : Projection A B) : CompactSpace P.q.ker :=
  isCompact_iff_compactSpace.mp (isClosed_eq P.cont continuous_const).isCompact

def model (P : Projection A B) (b : B) : RowMap P.q.ker (ChartInertia b P.e ⊤ ⊤)
    (((P.group b).B (G0 A)).subtype.comp ((P.group b).i (G0 A))) where
  t := (P.group b).π
  s := (P.group b).fiberMap
  cont := (P.group b).continuous
  geom := (P.group b).fiber_cont
  surj := (P.group b).fiber_surj
  commute _ := rfl
  generates := by
    have : CompactSpace (P.group b).p.ker := P.compact_kernel
    exact (P.group b).factor_fiber 1

theorem ker_eq (P : Projection A B) :
    (P.q.ker : Set Γ) = ImageFixingElements P.e := Set.ext P.kernel

abbrev system := (P.model b).system c

variable [Algebra k A] [Algebra k B] [IsScalarTower k A B]
    (S : (P.group b).Sequence (G0 A))

omit [Finite k] in
theorem determined (h : PushforwardHypotheses k (AlgebraicClosure k) b (system c) P.e) :
    Determined (system c) H₀ J₀ := by
  rw [P.ker_eq]
  obtain ⟨T,_,e⟩ := zFg_holds k (AlgebraicClosure k) ℓ A B b (system c) P.e h
  exact ⟨T,e⟩

omit [Finite k] in
theorem finite_cycles (h : PushforwardHypotheses k (AlgebraicClosure k) b (system c) P.e) :
    FiniteDimensional ℂ Z₀ :=
  (P.model b).finite_cycles c (determined c h)

omit [FiniteDimensional ℂ V] in
theorem finite_classes [FiniteDimensional ℂ (adicCocycles κ.toRingHom
    (pull ρ (((P.group b).B (G0 A)).subtype.comp ((P.group b).i (G0 A)))))] :
    FiniteDimensional ℂ H¹₀ :=
  Module.Finite.of_surjective (adicCocycles.mkClass _ _) adicCocycles.onto

omit [Finite k] in
theorem represents (h : PushforwardHypotheses k (AlgebraicClosure k) b (system c) P.e)
    (g : Γ) :
    Represents (system c) (ImageFixingElements P.e) J₀ g
      (κ (character (S.directZero ρ) (P.q g) - character (S.directOne c) (P.q g))) := by
  rw [← P.ker_eq]
  have u := (P.model b).represents (κ := κ) (ρ := ρ) c S.fiber (conj_mem_Jn P.fixes)
    (determined c h) g
  exact (congrArg (Represents (system c) H₀ J₀ g) (congrArg κ (congrArg₂ (· - ·)
    (congrArg (LinearMap.trace ℂ _) (S.directZero_comp ρ (π₀ g)))
    (congrArg (LinearMap.trace ℂ _) (S.directOne_comp c (π₀ g)))))).mpr u

omit [Finite k] in
theorem inert (g : Γ) (e : (system c).ρ g = 1)
    (h : ∀ r ∈ ContinuousRowCocycles (system c) (ImageFixingElements P.e) J₀,
      cj (system c) g r = r) :
    S.directZero ρ (P.q g) = 1 ∧ S.directOne c (P.q g) = 1 := by
  rw [← P.ker_eq] at h
  have u := (P.model b).inert (κ := κ) (ρ := ρ) c S.fiber (conj_mem_Jn P.fixes) g e h
  exact ⟨(S.directZero_comp ρ (π₀ g)).trans u.1,(S.directOne_comp c (π₀ g)).trans u.2⟩

omit [Finite k] [IsScalarTower k A B] in
theorem zero_trace (p : PushforwardCoinvariantData k (AlgebraicClosure k) b (system c) P.e P.q)
    (g : Γ₀) : (M p.R0 g⁻¹).trace = κ (character (S.directZero ρ) g) := by
  obtain ⟨y,rfl⟩ := P.onto g
  have eq := p.eq y⁻¹
  rw [map_inv P.q] at eq
  rw [← p.bs.tr eq,← P.ker_eq]
  have l : (Q₀).projection (π₀ y) = P.q y := rfl
  rw [← l,character,S.directZero_comp ρ (π₀ y)]
  exact (P.model b).fixed_trace c S.fiber y

end Projection
end Relative
end CatLib.Frobenius.Gln
