/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:39:04 +08:00
-/
import integrations.gln.HeckeSpecialization

/-! # Reducing the comparison of the two Whittaker sums

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/ConverseTheorem/
CentralCharacter.lean. The normalized spherical value forces the
central multiplier into the coefficient ring.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]

open Cv Cv.Approximation₂ Cv.CentralCharacter₂
variable {L : Type} [Field L] {F : AdditiveCharacterFrame k K L}
  {r : ℕ} {a : P k K → E}
variable {s : Specialization L E}
    {w : Sat k K L} {Wh : Fam k K (r+2) → L}
    {κ κ' : Fam k K (r+1) → L} {t t' : Fam k K (r+1)}
    {T : Finset (P k K)}

/-- Only agreement after specialization at the indicated local inputs
is needed. The original sums in characteristic zero can differ. -/
def Compares (s : Specialization L E) (F : AdditiveCharacterFrame k K L)
    (T : Finset (P k K)) (Wh : Fam k K (r+2) → L) (κ κ' : Fam k K (r+1) → L) : Prop :=
  ∀ x ∉ T, ∀ ξ y, IsAdelicFamily y →
    s.equal (WhittakerCosetSum 1 Wh κ (gx F x ξ) y)
      (WhittakerCosetSum (cy (r+2) K) Wh κ' (gx F x ξ) y)

theorem Compares.approx (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (hw : HasRankAndHeckeDeterminant F (r+2) w) (h : Sph F w Wh)
    (hk : Kap F t κ) (hk' : Kap F t' κ')
    (integ : ∀ g, IsAdelicFamily g → Wh g ∈ s.O)
    (cmp : Compares s F T Wh κ κ') {g} (hg : Good F T g) :
    s.equal (WhittakerCosetSum 1 Wh κ g 1)
      (WhittakerCosetSum (cy (r+2) K) Wh κ' g 1) := by
  obtain ⟨x,hx,ξ,z,u,y,az,ay,cz,ku,e⟩ := hg
  obtain ⟨_,c,_,hc⟩ := cen purityMain_kf hF hw h az.toFinset z (cen_sc cz)
    fun V m => by_contra fun b => m (az.mem_toFinset.mpr b)
  have hz : c ∈ s.O := by
    let a := tp F.pi fun i : Fin (r+2) => ((i : ℕ) : ℤ) • F.D
    have ha : IsAdelicFamily a := isAdelicFamily_tp_of_units _ _
    have wh : Wh a = 1 := h.2.2.2.2
    simpa only [hc _ ha,wh,mul_one] using integ _ (ad_mul ha az)
  have a1 : IsAdelicFamily ((fun V => up (y V)) * gx F x ξ) :=
    ad_mul (ad_map (fun _ _ => up_K matrix_identities_hold) ay) (ad_single _ _)
  have a2 : IsAdelicFamily (Cv.off F y) :=
    ay.subset fun V a b => a (by unfold Cv.off; split_ifs; exacts [one_mem _,b])
  have d (a : GL (Fin (r+2)) K) (b : Fam k K (r+1)) (f) (hf : Kap F b f) :
      WhittakerCosetSum a Wh f g 1 = c * WhittakerCosetSum a Wh f (gx F x ξ) (Cv.off F y) := by
    rw [series_eq_of_eq_outside h a f
      (g' := (fun V => up (y V)) * gx F x ξ * u * z) (fun V hV => by
        rw [Subgroup.mem_center_iff.mp cz]
        simpa [Cv.off,hV,mul_assoc] using congrFun e V),
      series_mul_right_eq_mul hF a f (ad_mul a1 (ad_K (KN_zero_iff_forall_mem_Kx.mp ku))) hc,
      series_mul_right_eq_mul hF a f a1 (c := 1) (fun g hg => by rw [h.2.2.1 g u hg ku,one_mul]),
      one_mul]
    refine congrArg _ (finsum_congr fun i => congrArg₂ _
      (sph_congr h fun V hV => ?_) (kap_congr hf fun V hV => ?_))
    · simp [Cv.off,hV,up_hom matrix_identities_hold,mul_assoc]
    · simp [Cv.off,hV]
  rw [d _ t κ hk,d _ t' κ' hk']
  exact (cmp x hx ξ _ a2).scale hz

end Modular

open Lean in
run_cmd do
  for name in [``Modular.Compares.approx] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
