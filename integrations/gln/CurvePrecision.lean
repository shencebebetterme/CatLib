/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:35:03 +08:00
-/
import integrations.gln.CurveWitness

/-! # A single finite quotient controls all full curve companions -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Set Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace TameLine
open External.Companion.Affine External.Companion.Affine.NormalExtension
variable {J k V : Type} [Field k] [Finite k] [Finite J] {A : ProfiniteGrp.{0}}
    [IsIntegrallyClosed (MvPolynomial J k)]
    {π : (NormalExtension.generic (MvPolynomial J k)).G →* A} {D : MvPolynomial J k}
    {t p ℓ r n : ℕ} [Fact t.Prime] [CharP k t] [Fact p.Prime] [Fact ℓ.Prime]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ A V} {S : Set (PadicAlgCl ℓ)} {δ : ℝ}
open External.Companion.Affine.Jets Polynomial RatFuncValuations RatFuncFinitePlaces
variable {Q : Type} [Group Q] [TopologicalSpace Q]
    {q : (NormalExtension.generic (MvPolynomial J k)).G →* Q}
    {E : MvPolynomial J k} {f : J → k[X]}
local notation "R₀" => MvPolynomial J k
local notation "M₀" => NormalExtension.generic R₀
local notation "Ω₀" => Cl (RatFunc k)
local notation "Γ₀" => GK (RatFunc k)
variable {C : Specialization q (Line.parameter f) (Cl (RatFunc k))}
    {τ : Representation ℂ (GK (RatFunc k)) V} {ε : ℝ}

omit [Finite J] [FiniteDimensional ℂ V] in
theorem Witness.kernel [DiscreteTopology Q]
    (w : Witness t D E π ι ρ C τ) (le : D ∣ E)
    (bd : ∀ z, (∃ d, (M₀).Occurs D t d z⁻¹) → q z = 1 →
      ‖ι (character ρ (π z)) - ι (character ρ 1)‖ ≤ ε) :
    ∀ z ∈ C.map.ker, ‖ι (character τ z) - ι (character τ 1)‖ ≤ ε := by
  intro z hz
  have op : IsOpen (C.map.ker : Set Γ₀) :=
    (isOpen_discrete ({1} : Set Q)).preimage C.cont
  have c : Continuous (fun z => ι (character τ z)) := w.cont (LinearMap.trace ℂ V)
  refine closure_minimal ?_ (isClosed_le (c.sub continuous_const).norm continuous_const)
    (op.inter_closure ⟨hz,w.dense z⟩)
  rintro g ⟨m,d,a,⟨F,_,i,y,n,k,r⟩,l,e⟩
  have u : (M₀).Occurs D t d a := by
    refine ⟨F,inferInstance,i,y,?_,k,r⟩
    exact ne_zero_of_dvd_ne_zero n (map_dvd _ (map_dvd _ le))
  have h := bd a⁻¹ ⟨d,by rwa [inv_inv]⟩ (by rw [map_inv,l]; exact m)
  rw [map_inv,← e] at h
  have one : character τ 1 = character ρ 1 := by rw [character,character,map_one τ,map_one ρ]
  exact one.symm ▸ h

/-- Uniform control on curves whose map to the chosen finite group
is onto, including conjugate Frobenius elements. -/
def Precision (t : ℕ) [Fact t.Prime] [CharP k t] (D E : R₀) (π : (M₀).G →* A)
    (ι : ℂ ≃+* PadicAlgCl ℓ) (ρ : Representation ℂ A V) (q : (M₀).G →* Q) (δ : ℝ) : Prop :=
  ∀ {f : J → k[X]} (C : Specialization q (Line.parameter f) Ω₀), Function.Surjective C.map →
    ∀ τ : Representation ℂ Γ₀ V, Witness t D E π ι ρ C τ →
      ∀ x y, IsConj (C.map x) (C.map y) →
        dist (ι (character τ x)) (ι (character τ y)) ≤ δ

variable (T : System t D π κ ι ρ S r)

include T in
theorem System.precision (b : ∃ d, Nonempty (Point D t d)) (pos : 0 < δ) :
    ∃ (N : OpenNormalSubgroup (M₀).G) (E : R₀), E ≠ 0 ∧ D ∣ E ∧
      (M₀).Unramified E (QuotientGroup.mk' N.toSubgroup) ∧
      Precision t D E π ι ρ (QuotientGroup.mk' N.toSubgroup) δ := by
  obtain ⟨ε,ep,est⟩ := uniform_coset_trace V ι.toRingHom pos
  obtain ⟨N,bd⟩ := T.generic_near b ε ep
  have nz : D ≠ 0 := by
    obtain ⟨d,⟨x⟩⟩ := b
    exact fun e => x.property ((congrArg (MvPolynomial.aeval x.val) e).trans (map_zero _))
  obtain ⟨a,ha,h⟩ := Jets.shrink (R := R₀) N
  let q := QuotientGroup.mk' N.toSubgroup
  have : DiscreteTopology ((M₀).G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have un : (M₀).Unramified a q := fun g m => (QuotientGroup.eq_one_iff _).mpr (h m)
  have le : D ∣ a*D := dvd_mul_left _ _
  refine ⟨N,a*D,mul_ne_zero ha nz,le,un.shrink (dvd_mul_right _ _),?_⟩
  intro f C onto τ w x y conj
  have near := w.kernel le (ε := ε) (fun z hz k => by
    have h := bd z hz ((QuotientGroup.eq_one_iff _).mp k)
    change ‖ι (character ρ (π z)) - ι (character ρ (π 1))‖ ≤ ε at h
    rwa [map_one π] at h)
  obtain ⟨g,e⟩ := isConj_iff.mp conj
  obtain ⟨b,rfl⟩ := onto g
  let z := b*x*b⁻¹
  have m : z⁻¹*y ∈ C.map.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
    unfold z
    rw [map_mul,map_mul,map_inv]
    exact e
  have : CompactSpace Γ₀ := absoluteGaloisCompact_holds _
  have h := est Γ₀ C.map.ker τ w.cont near z _ m
  have ch : character τ x = character τ z := character_conj τ (isConj_iff.mpr ⟨b,rfl⟩)
  rw [mul_inv_cancel_left,← ch] at h
  rw [dist_comm,dist_eq_norm]
  exact h.le

end TameLine
end CatLib.Frobenius.Gln
