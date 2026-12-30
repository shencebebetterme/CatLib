/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:21:51 +08:00
-/
import integrations.gln.InvariantCurve
import integrations.gln.LineDetection
import integrations.gln.FinitePlaces
import integrations.gln.AffineChebotarev
import CatLib.FusionCategory.Frobenius.OpenChart

/-! # Comparing invariant eigenvalues on an affine chart -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Affine Affine.NormalExtension Polynomial
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree GeometricIndexFinite
open Set FunctionFieldLFunctionRoots LocalFactorRoots
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open scoped Classical

namespace Chart
variable {J k : Type} [Field k] [Finite k] [Finite J]
  {P : NormalExtension (MvPolynomial J k)} {D : MvPolynomial J k} {C : Constants P k}
  {t : ℕ} [Fact t.Prime] [CharP k t]
  (X : OpenChart C D) (b : ∃ n : ℕ+, Nonempty (Point D t n))
local notation "Γ" => GeometricGaloisSubgroup₇ t (⊤ : Subgroup (GK (RatFunc k)))
def arithmeticTests : Set X.A := {x | x⁻¹ ∈ ((X.unramified.classes t).tests b).forward}

theorem curves {a : X.A} (ha : X.d a = External.Companion.frobenius)
    (L : OpenNormalSubgroup X.B) :
    ∃ (Z : ValuationSubringSet (RatFunc k)) (v : GK (RatFunc k) →* X.A) (s : Γ →* X.B),
      Z.Finite ∧ (∃ x ∈ Z, x ≠ ⊤) ∧ Continuous v ∧
      (∀ g ∈ InertiaOff₂ Z, v g = 1) ∧ (∀ x, v x.val = X.i (s x)) ∧ FullMod L s ∧
      (∀ g : GK (RatFunc k), (∀ x ∈ kSet (K := RatFunc k) t, g x = x ^ Nat.card k) →
        ∃ y, v g = X.i y * a) ∧
      ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → v g ∈ arithmeticTests X b := by
  let infPlace : Line.Place k := pl none
  obtain ⟨w,hw⟩ := RankOneTwistsMain.up1 infPlace.val
  have one : infPlace.deg = 1 := deg_none
  obtain ⟨_,y,fr⟩ := Line.at_rational (t := t) (v := infPlace) hw one
  have global := ratFunc_isFunField k
  have pow := constants_at (t := t) global (v := infPlace) hw fr
  rw [one,pow_one] at pow
  obtain ⟨M,test⟩ := X.inclusion.degree_test X.d X.continuous_degree (fun x => x.property) L
  have h : Line.PolynomialMaps (X.unramified.classes t) (1 : X.A →* X.A) :=
    Line.polynomial_maps t X.cont X.unramified (r := 1)
      (fun _ _ => rfl) one_pos (by simp)
  have d := dense_affine X.unramified X.cont X.onto b
  obtain ⟨f,nz,T,full⟩ := h.onto b d M
  have dv : Degrees k t (X.d.comp T.map) :=
    T.degrees X.continuous_degree (C.classes X.unramified X.degree)
  have geo (g : Γ) : X.d (T.map g.val) = 1 := by
    have h := dv g.val 0 (fun x hx => by rw [pow_zero,pow_one]; exact g.property.2 ⟨x,hx⟩)
    rwa [pow_zero] at h
  let s : Γ →* X.B := (T.map.comp (Γ).subtype).codRestrict X.d.ker geo
  refine ⟨B2.sS (Line.cut nz),T.map,s,(Line.cut nz).finite_toSet.image _,
    ⟨_,hw.symm ▸ mS.mpr (Line.infinity nz),hw.symm ▸ infPlace.property.2⟩,T.cont,?_,
    fun _ => rfl,?_,?_,?_⟩
  · rintro g ⟨u,hu,m⟩
    obtain ⟨v,hv⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := k) hu.1
    have o : v ∉ Line.cut nz := fun l => hu.2 (hv ▸ mS.mpr l)
    exact T.outside v o g ⟨u,hv.symm,m⟩
  · intro x
    obtain ⟨g,hg⟩ := full (X.i x)
    have z : Dense {g : GK (RatFunc k) | ∃ n : ℕ,
        ∀ x ∈ kSet (K := RatFunc k) t, g x = x ^ ((Nat.card k)^n)} :=
      dense_setOf_of_forall_frobAt global _ (finite_empty : (∅ : Set (Line.Place k)).Finite)
        fun _ _ _ k _ p => ⟨_,constants_at global k p⟩
    obtain ⟨u,m,n,pw⟩ := z.inter_open_nonempty {u | (X.i x)⁻¹ * T.map u ∈ M}
      (M.isOpen.preimage (continuous_const.mul T.cont)) ⟨g,hg⟩
    let v : Γ := ⟨_,powers_geometric y pow u n pw⟩
    refine ⟨v,test x (T.map u) (T.map y) n m (dv u n pw) _ ?_⟩
    change T.map (u * (y^n)⁻¹) = _
    rw [map_mul,map_inv,map_pow]
  · intro g hg
    have q : X.d (T.map g) = External.Companion.frobenius := by
      simpa only [pow_one,MonoidHom.comp_apply] using dv g 1 (by simpa only [pow_one] using hg)
    exact ⟨⟨T.map g * a⁻¹,show X.d _ = 1 by rw [map_mul,map_inv,q,ha,mul_inv_cancel]⟩,
      (inv_mul_cancel_right _ _).symm⟩
  intro v hv g hg
  obtain ⟨n,x,z⟩ := T.frobenius_point hv hg
  exact ⟨n.val,n.pos,_,(X.unramified.classes t).represents b x,z.symm⟩

variable {V W : Type} {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}

theorem invariants (hp : p ≠ t) (hl : ℓ ≠ t) {a : X.A}
    (ha : X.d a = External.Companion.frobenius)
    {ρ : Representation ℂ X.A V} {τ : Representation ℂ X.A W}
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (small : ∀ g ∈ arithmeticTests X b, ∀ z ∈ (ρ g).charpoly.roots, ‖z‖ < 1)
    (match_at : ∀ g ∈ arithmeticTests X b, (ρ g).charpoly = (τ g).charpoly) :
    (X.inclusion.invariantRoots ρ a).filter (fun z => middleRadius (Nat.card k) ≤ ‖z‖) =
    (X.inclusion.invariantRoots τ a).filter (fun z => middleRadius (Nat.card k) ≤ ‖z‖) :=
  invariant_curve hp hl X.inclusion (ratFunc_isFunField k) a _
    (curves X b ha) c d small match_at

end Chart
end CatLib.Frobenius.Gln
