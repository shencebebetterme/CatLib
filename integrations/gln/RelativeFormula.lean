/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:44:11 +08:00
-/
import integrations.gln.RelativeSpreading

/-! # Relative trace formula at every lift of a base point -/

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

open FibrationGenerators
variable [Algebra k A] [Algebra k B] [IsScalarTower k A B]
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
local notation "k₀" => AlgebraicClosure k

/-- The factor in front of the ordinary cohomological trace comes
from the dualizing twist in the trace formula on the affine curve. -/
def Formula (k : Type) [Field k] [Algebra k A] [Algebra k B]
    (b : B) (X : LadicGaloisSystem ℓ B) (a : A)
    (σ : Representation ℂ Γ₀ V) (τ : Representation ℂ Γ₀ W) (κ : ℂ ≃+* PadicAlgCl ℓ) : Prop :=
  ∀ n, 1 ≤ n → ∀ u : A →ₐ[k] AlgebraicClosure k, u a ≠ 0 → ∀ g, Frb u n g →
    ∑ᶠ w ∈ RationalFibrePoints b n u, X.tr n w =
      (Nat.card k : E₀)^n * κ (character σ g - character τ g)

omit [Finite k] in
theorem tr_rows {σ : Representation ℂ Γ₀ V} (d : PlaceContinuous κ.toRingHom σ)
    (hb : Base k k₀ ℓ) {a : A} (ha : Nice k A a) (h : Unram k a σ)
    {n : ℕ} {u : A →ₐ[k] k₀} (hu : u a ≠ 0) {g : Γ₀} (hg : Frb u n g) :
    (rows d).tr n u = κ (character σ g) :=
  (tr_eq pts_holds hb ha ((row_unr d).mpr h) hu hg).trans (row_trace d g)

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
variable (S : (P.group b).Sequence (G0 A))
    [FiniteDimensional ℂ (adicCocycles κ.toRingHom
      (pull ρ (((P.group b).B (G0 A)).subtype.comp ((P.group b).i (G0 A)))))]
    [FiniteDimensional ℂ (adicH1 κ.toRingHom
      (pull ρ (((P.group b).B (G0 A)).subtype.comp ((P.group b).i (G0 A)))))]

omit [Finite k] in
theorem formula (h : PushforwardHypotheses k k₀ b (system c) P.e) :
    ∃ a, Nice k A a ∧ Unram k a (S.directZero ρ) ∧ Unram k a (S.directOne c) ∧
      Formula k b (system c) a (S.directZero ρ) (S.directOne c) κ := by
  obtain ⟨a,G⟩ := good_fiber h
  have c₀ := S.continuous_zero c
  have c₁ := S.continuous_one c
  obtain ⟨d,dd,hd,ud⟩ := G.unramified h.1 (rows c₀)
    fun y e m => (row_one c₀ _).mpr (inert c S y e m).1
  obtain ⟨f,df,hf,uf⟩ := G.unramified h.1 (rows c₁)
    fun y e m => (row_one c₁ _).mpr (inert c S y e m).2
  have t := dvd_mul_right d f
  have nice := nice_dvd hd t (mul_ne_zero hd.1 hf.1)
  have u₀ := (row_unr c₀).mp (unr_dvd ud t)
  have u₁ := (row_unr c₁).mp (unr_dvd uf (dvd_mul_left f d))
  refine ⟨d*f,nice,u₀,u₁,?_⟩
  intro n hn u hu g hg
  obtain ⟨y,hy,H⟩ := G.trace n hn u (mem_PQ_of_dvd (dd.trans t) ⟨hu,rat_of_frb hg⟩)
  rw [H _ (represents c S h y),map_sub,map_sub,
    ← tr_rows c₀ h.1 nice u₀ hu hy,← tr_rows c₁ h.1 nice u₁ hu hy,
    tr_rows c₀ h.1 nice u₀ hu hg,tr_rows c₁ h.1 nice u₁ hu hg]

end Projection
end Relative
end CatLib.Frobenius.Gln
