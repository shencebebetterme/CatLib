/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:46:52 +08:00
-/
import integrations.gln.RelativeWeights

/-! # Comparing the direct images of two systems with the same point polynomials -/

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

variable {V' W' : Type} [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
    {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* PadicAlgCl p}
    {σ : Representation ℂ (FractionFieldGaloisGroup A) V}
    {τ : Representation ℂ (FractionFieldGaloisGroup A) W}
    {σ' : Representation ℂ (FractionFieldGaloisGroup A) V'}
    {τ' : Representation ℂ (FractionFieldGaloisGroup A) W'}
    {b : B} {a : A} {X : LadicGaloisSystem ℓ B} {Y : LadicGaloisSystem p B}

def SameTraces (k : Type) [Field k] [Algebra k B] (b : B)
    (X : LadicGaloisSystem ℓ B) (Y : LadicGaloisSystem p B)
    (κ : ℂ ≃+* PadicAlgCl ℓ) (ι : ℂ ≃+* PadicAlgCl p) : Prop :=
  ∀ n, 1 ≤ n → ∀ w ∈ RationalPointsOfBasicOpen k (AlgebraicClosure k) b n,
    κ.symm (X.tr n w) = ι.symm (Y.tr n w)

omit [Finite k] in
theorem same_traces {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ W}
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom ρ')
    (hb : Base k k₀ ℓ) (hb' : Base k k₀ p) (nice : Nice k B b) (H : Compatible k b ρ ρ') :
    SameTraces k b (rows c) (rows d) κ ι := by
  intro n hn w hw
  obtain ⟨g,hg⟩ := exists_frb_of_mem_PQ pts_holds hb nice hw
  rw [tr_rows c hb nice H.left hw.1 hg,tr_rows d hb' nice H.right hw.1 hg,
    κ.symm_apply_apply,ι.symm_apply_apply]
  simpa using H.matching.powers (a := g) (d := n) ⟨hn,w,hw.1,hg⟩ 1

omit [Finite k] [IsScalarTower k A B] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem Formula.sum (F : Formula k b X a σ τ κ)
    {n : ℕ} (hn : 1 ≤ n) {u : A →ₐ[k] k₀} (hu : u a ≠ 0)
    {g : Γ₀} (hg : Frb u n g) :
    ∑ᶠ w ∈ RationalFibrePoints b n u, κ.symm (X.tr n w) =
      (Nat.card k : ℂ)^n * (character σ g - character τ g) := by
  have e := congrArg κ.symm (F n hn u hu g hg)
  rw [map_mul,map_pow,map_natCast,κ.symm_apply_apply] at e
  refine Eq.trans ?_ e
  exact (κ.symm.toAddEquiv.map_finsum _ |>.trans (finsum_congr fun w =>
    κ.symm.toAddEquiv.map_finsum _)).symm

omit [IsScalarTower k A B] in
theorem Images.compare (I : Images k b X a σ τ κ) (J : Images k b Y a σ' τ' ι)
    (H : SameTraces k b X Y κ ι) :
    PurePair k a σ σ' ∧ MixedPair k a τ τ' := by
  have nq : 0 < Nat.card k := Nat.card_pos
  have step (g : Γ₀) (n : ℕ) (h : (g,n) ∈ points k a) :
      (σ g).charpoly = (σ' g).charpoly ∧ (τ g).charpoly = (τ' g).charpoly := by
    apply separate_roots _ (fun z => ‖z‖ = 1) (I.pure g n h)
      (fun z hz => (I.small g n h z hz).ne) (J.pure g n h) (fun z hz => (J.small g n h z hz).ne)
    apply alternating_roots ((Group.isUnit g).map σ) ((Group.isUnit g).map τ)
      ((Group.isUnit g).map σ') ((Group.isUnit g).map τ')
    intro m hm
    obtain ⟨hn,u,hu,hg⟩ := h
    rw [← map_pow,← map_pow,← map_pow,← map_pow]
    have hnm : 1 ≤ n*m := Nat.mul_pos hn hm
    apply mul_left_cancel₀ (pow_ne_zero (n*m) (Nat.cast_ne_zero (R := ℂ) |>.mpr nq.ne'))
    exact (I.formula.sum hnm hu (isFrobenius_pow₂ hg m)).symm.trans
      ((finsum_mem_congr rfl fun z hz => H _ hnm z ⟨hz.1,hz.2.1⟩).trans
      (J.formula.sum hnm hu (isFrobenius_pow₂ hg m)))
  exact ⟨⟨⟨I.zero,J.zero,fun g n h => (step g n h).1⟩,I.pure,J.pure⟩,
    ⟨⟨I.one,J.one,fun g n h => (step g n h).2⟩,I.small,J.small⟩⟩

end Relative
end CatLib.Frobenius.Gln
