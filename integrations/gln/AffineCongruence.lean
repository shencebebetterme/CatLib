/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:37:21 +08:00
-/
import integrations.gln.TraceDescent

/-! # Frobenius congruences on a principal open of affine space -/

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
variable (T : System t D π κ ι ρ S r)

include T in
theorem System.near (b : ∃ d, Nonempty (Point D t d))
    (j : (M₀).Fundamental D →* A) (square : ∀ g, j ((M₀).project D g) = π g) :
    NearIdentity ι.toRingHom ((((M₀).unramified D).classes t).tests b).forward (pull ρ j) := by
  intro δ pos
  obtain ⟨N,E,ne,le,u,P⟩ := T.precision b pos
  let q := QuotientGroup.mk' N.toSubgroup
  have : DiscreteTopology ((M₀).G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have : Finite ((M₀).G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have c : Continuous q := QuotientGroup.continuous_mk
  have s : Function.Surjective q := QuotientGroup.mk'_surjective _
  have v := P.classes T u c s ne le
  obtain ⟨L,h⟩ := descended_estimate T u c s ne le v
  refine ⟨L,?_⟩
  rintro z ⟨d,hd,y,hy,conj⟩ hz
  obtain ⟨x,rfl⟩ := (((M₀).unramified D).classes t).mem hd |>.mp hy
  rw [← character_conj (pull ρ j) conj]
  obtain ⟨a,eq⟩ := isConj_iff.mp conj.symm
  have b := h _ x (eq ▸ (show a * z * a⁻¹ ∈ L from Subgroup.Normal.conj_mem inferInstance z hz a))
  change ‖ι (character ρ (j ((M₀).project D ((M₀).atPoint (evalPoint x)).g)⁻¹)) -
    ι (character ρ (j 1))‖ ≤ δ
  rw [map_one j,map_inv j,square,← dist_eq_norm]
  exact b

open Lean in
run_cmd do
  for name in [``System.witness, ``System.precision, ``Precision.classes,
      ``extend_kernel, ``descended_estimate, ``System.near] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end TameLine
end CatLib.Frobenius.Gln
