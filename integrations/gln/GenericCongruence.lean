/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:57:35 +08:00
-/
import integrations.gln.GenericLimits

/-! # Congruences near the identity of the generic Galois group -/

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

open External.Companion.Evaluation Topology LocalSystemEquidistribution Valuations Geometric
local notation "K₀" => AlgebraicClosure k
local notation "R₀" => MvPolynomial J k
local notation "M₀" => NormalExtension.generic R₀
local notation "G₀" => FractionFieldGaloisGroup R₀
local notation "S₀" => LocalSystemEquidistribution.Ab R₀
variable {U : Type} {u : Ultrafilter U} (T : System t D π κ ι ρ S r)

include T in
theorem System.generic_near (b : ∃ d, Nonempty (Point D t d)) :
    NearIdentity ι.toRingHom {g | ∃ d, (M₀).Occurs D t d g⁻¹} (pull ρ π) := by
  have : CompactSpace (FractionFieldGaloisGroup R₀) := absoluteGaloisCompact_holds _
  let f : G₀ →* (M₀).G := restrictDeck R₀
  have op : IsOpenMap f := f.isOpenMap_of_sigmaCompact restrict_surj restrict_cont
  apply NearIdentity.of_open f op
  apply NearIdentity.of_eventually
  intro ε pos
  apply local_test
  intro I u a l h
  have occ (i) : ∃ d : ℕ+, At k D d.val ((a i)⁻¹) := by
    obtain ⟨d,L,_,_,y,nz,_,act⟩ := h i
    refine ⟨d,(at_iff t).mpr ⟨L,inferInstance,y,nz,fun s => ?_⟩⟩
    rw [map_inv,← FiniteField.natCard_extension k t d.val]
    exact act s
  choose d hd using occ
  have inv : Tendsto (fun i => (a i)⁻¹) (u : Filter I) (𝓝 1) := by simpa using l.inv
  have bd := T.limit_at b pos _ inv d hd
  filter_upwards [bd] with i m
  change dist (ι (character ρ (π (f (a i))))) (ι (character ρ (π (f 1)))) ≤ ε
  rw [map_one f,map_one π]
  rw [map_inv,map_inv,inv_inv] at m
  exact m

open Lean in
run_cmd do
  for name in [``System.generic_near, ``System.compare_limit, ``System.pair] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"


end TameLine
end CatLib.Frobenius.Gln
