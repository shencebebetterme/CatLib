/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:46:05 +08:00
-/
import integrations.gln.RelativeEigenvalues

/-! # Weights of both direct images on the same principal open -/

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

structure Images (k : Type) [Field k] [Algebra k A] [Algebra k B]
    (b : B) (X : LadicGaloisSystem ℓ B) (a : A)
    (σ : Representation ℂ Γ₀ V) (τ : Representation ℂ Γ₀ W) (κ : ℂ ≃+* PadicAlgCl ℓ) : Prop where
  nz : a ≠ 0
  zero : Unram k a σ
  one : Unram k a τ
  formula : Formula k b X a σ τ κ
  pure : PureOver (points k a) σ
  small : Small k a τ

variable {σ : Representation ℂ (FractionFieldGaloisGroup A) V}
    {τ : Representation ℂ (FractionFieldGaloisGroup A) W}
    {P : Projection A B} {b : B} {a : A} {X : LadicGaloisSystem ℓ B}

omit [Finite k] [IsScalarTower k A B] in
theorem Images.shrink (I : Images k b X a σ τ κ) {a' : A} (nz : a' ≠ 0) (d : a ∣ a') :
    Images k b X a' σ τ κ := by
  have m (u : A →ₐ[k] k₀) (h : u a' ≠ 0) : u a ≠ 0 :=
    fun e => h (eq_zero_of_zero_dvd (e ▸ map_dvd u d))
  have sub (g : Γ₀) (n : ℕ) : At k a' n g → At k a n g :=
    fun ⟨u,h,z⟩ => ⟨u,m _ h,z⟩
  exact ⟨nz, fun g h => I.zero g (sub _ _ h), fun g h => I.one g (sub _ _ h),
    fun n hn u h => I.formula n hn u (m _ h),
    fun g n h => I.pure g n ⟨h.1,sub g n h.2⟩,fun g n h => I.small g n ⟨h.1,sub g n h.2⟩⟩

omit [Finite k] in
theorem Formula.images (F : Formula k b X a σ τ κ)
    (c : PlaceContinuous κ.toRingHom σ) (d : PlaceContinuous κ.toRingHom τ)
    (na : a ≠ 0) (u₀ : Unram k a σ) (u₁ : Unram k a τ)
    (h : PushforwardHypotheses k k₀ b X P.e)
    (hp : IsPureOfModulus k k₀ X b κ.symm.toRingHom 1)
    (same : ∀ (p : PushforwardCoinvariantData k k₀ b X P.e P.q) g,
      (M p.R0 g⁻¹).trace = κ (character σ g)) :
    ∃ a', Images k b X a' σ τ κ := by
  have r := P.restriction (k := k)
  obtain ⟨p⟩ := nonempty_pushforwardCoinvariantData pts_holds pushforward_holds h r
    (fun g x => (P.act g x).symm)
  obtain ⟨aR,nR,hk⟩ := fd_ex pushforward_and_res_holds.2 h
  have m (u : A →ₐ[k] k₀) (hu : u (a * p.a * aR) ≠ 0) :
      (u a ≠ 0 ∧ u p.a ≠ 0) ∧ u aR ≠ 0 := by
    simpa only [map_mul,mul_ne_zero_iff] using hu
  have shrink (g : Γ₀) (n : ℕ) : At k (a * p.a * aR) n g → At k a n g :=
    fun ⟨u,h,z⟩ => ⟨u,(m u h).1.1,z⟩
  refine ⟨a * p.a * aR,mul_ne_zero (mul_ne_zero na p.nice.1) nR,
    fun g h => u₀ g (shrink _ _ h),fun g h => u₁ g (shrink _ _ h),
    fun n hn u h => F n hn u (m u h).1.1,?_,?_⟩
  · rintro g n ⟨hn,u,hu,hg⟩ x hx
    have e := roots_of_trace c p.R0 g fun i _ => same p (g^i)
    have z := p.pu pts_holds h.1 r h.2.2.1 one_pos hp n hn u (m u hu).1.2 g hg (κ x)
      (by rw [e]; exact Multiset.mem_map_of_mem κ hx)
    simpa using z
  rintro g n ⟨hn,u,hu,hg⟩
  obtain ⟨⟨hu₀,hu₁⟩,hu₂⟩ := m u hu
  obtain ⟨D,_,_,_,f,φ,K⟩ := hk u hu₂
  apply F.low d h p (same p) hn hu₀ hu₁ hg
  simpa using K.low h.1 (fun _ h => h) pts_holds pushforward_holds h.2.2.1 r p
    h.2.2.2.2.2.2 one_pos hp hn ⟨hu₁,rat_of_frb hg⟩

section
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
theorem images (h : PushforwardHypotheses k k₀ b (system c) P.e)
    (hp : PureOver (points k b) (pull ρ π₀)) :
    ∃ a, Images k b (system c) a (S.directZero ρ) (S.directOne c) κ := by
  obtain ⟨a,na,u,v,F⟩ := formula c S h
  exact F.images (S.continuous_zero c) (S.continuous_one c) na.1 u v h
    (row_pure (κ := κ) (ρ := pull ρ π₀) (c.comp (Q₀).continuous) hp) (zero_trace c S)

end Projection
end
end Relative
end CatLib.Frobenius.Gln
