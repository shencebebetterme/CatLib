/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:05:14 +08:00
-/
import integrations.gln.FrobeniusLifts

/-! # Arbitrarily deep Artin–Schreier frames with fixed auxiliary place

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), LFunctions/LocalFactorComparison/Main.lean.
We retain the matching rank-one Galois system and the full family
of auxiliary characters without supplying an upper characteristic-zero
system.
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

open Cv ConverseTheoremTwists TwoCharacters Supercuspidality UnramifiedCorrespondenceAssembly

open Cv.GodementJacquetCoefficient

theorem frame_family {ka : Type} [Field ka] [Algebra ka K] {l : ℕ} [Fact l.Prime]
    {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K}
    (j : HR.Qb →+* PadicAlgCl l) {sq : PadicAlgCl l}
    (ok : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p)
    (hs : sq ^ 2 = ↑(C.p ^ C.f)) {v : P ka K} (hv : v.1 ∉ S) :
    ∃ (m₁ : Sys C l S → ℕ) (pi : P ka K → Kˣ)
      (κ : Lo.κ v.1 → PadicAlgCl l), ∀ n : ℕ,
      ∃ (F : AdditiveCharacterFrame ka K (PadicAlgCl l)) (ch : Sys C l S),
      IsFrameWithGaloisCharacter m₁ F ch ∧ (∀ V, V ∈ F.S ↔ V.1 ∈ S) ∧
      F.v = v ∧ F.sq = sq ∧ n ≤ F.m ∧ F.pi = pi ∧ residueAdditiveCharacter F v = κ := by
  have := ok.2.2.1
  have kf := purityMain_kf
  have kl := localAlgebraFacts_holds
  have kc : CharacterFacts :=
    let t := ProductFormulaTraceTheory.join5d
    ⟨t.2.1,t.2.2.2.2.2.2.1,t.2.2.2.2.2.2.2.1,t.2.2.2.2.2.2.2.2.1⟩
  have hs' : sq ^ 2 = Nat.card ka := by rw [hs, ok.2.1]
  choose t ht using (FunctionFieldLFunctionRoots.base_holds ka K ok.2.2.2.1).1
  let pi : P ka K → Kˣ := fun V => Units.mk0 (t V) fun h => B.Voc_unif_ne_zero V (ht V) (by simp [h])
  obtain ⟨M, hM'⟩ := (ok.2.2.2.2.1.preimage (f := fun V : P ka K => V.1) Subtype.val_injective.injOn).exists_finset_coe
  have hM : ∀ V, V ∈ M ↔ V.1 ∈ S := fun V => by rw [← Finset.mem_coe, hM']; rfl
  obtain ⟨m₁, hF⟩ := kc.2.2.2 l ka K C S j sq ok hl hs M pi hM ht
  have ex : ∀ n : ℕ, ∃ (F : AdditiveCharacterFrame ka K (PadicAlgCl l)) (ch : Sys C l S), IsFrameWithGaloisCharacter m₁ F ch ∧ F.pi = pi ∧ F.S = M ∧ F.v = v ∧ F.sq = sq ∧ n ≤ F.m := fun n => by
    obtain ⟨m, hm, ch, D, as, Dv⟩ := kc.2.1 l ka K C S j sq ok hl hs {v} (n + m₁ (tr0 l C S) + 1) (by simpa using hv)
    obtain ⟨gen, om, ψ, be, hF⟩ := hF m ch D (by omega) as
    have E := FunctionalEquationPowerSeries.ev_of kf kl be
    have M0 : M.Nonempty := (s_ne E ok v).imp fun V a => (hM V).2 a
    have DM : ∀ z ∈ M, D z = 0 := fun z a => by
      obtain ⟨-, -, -, _, _, _, -, -, -, as⟩ := as
      exact ((as z _ (ht z)).1 ((hM z).1 a)).1
    have wl : ∀ mu : Sys C l S, mu.c = 1 → mu.d = 1 → (Set.range mu.ρ).Finite → m₁ mu ≤ m → ∃ ch', IsSplitPlaceCharacterData (D - (2 * m) • FunctionFieldLFunctionRoots.fD M) om ψ pi M m ch' ∧
        ∀ V ∉ M, (ch.sat ka).mul (mu.sat ka) V = chS pi ch' V := fun mu a b c d => by
      obtain ⟨c', u, x, w⟩ := hF mu a b c d
      exact ⟨c', FunctionalEquationPowerSeries.divisor_condition_of_character_eq E.hp M0 (by omega) DM u w, x⟩
    obtain ⟨c₀, W₀, v0⟩ := wl _ rfl rfl fin0 (by omega)
    exact ⟨⟨gen, D, om, ψ, pi, M, m, v, c₀, sq⟩, ch, ⟨⟨E.fr, E.hp, M0, W₀.2.1, (hM v).not.2 hv, Dv v (by simp), DM, hs', W₀.2.2.2.1, W₀.2.2.2.2⟩, as,
      fun V a => by simpa [mul_of _ (satake_trivial_system_eq_singleton_one ok V)] using v0 V a, wl⟩, rfl, rfl, rfl, rfl, by dsimp only; omega⟩
  clear hF
  clear_value pi
  obtain ⟨F₀, _, ⟨fo₀, -⟩, -, eS, -⟩ := ex 0
  have E₀ : IsTwistedFormulaFrame F₀ := ⟨kf, kl, fo₀.1, fo₀.2.1⟩
  have s0 := E₀.sq_ne hs'
  have dg := E₀.deg_ne
  have : Finite (Lo.κ v.1) := (E₀.loc v).2.choose_spec.1.1
  obtain ⟨κ, hκ⟩ := pigeon (Set.Finite.pi' fun _ : Lo.κ v.1 => pow_fin (1 : PadicAlgCl l) (Nat.card_pos (α := ka)).ne')
    (fun (n : ℕ) κ => ∃ (F : AdditiveCharacterFrame ka K (PadicAlgCl l)) (ch : Sys C l S), IsFrameWithGaloisCharacter m₁ F ch ∧ F.pi = pi ∧ F.S = M ∧ F.v = v ∧ F.sq = sq ∧ n ≤ F.m ∧ residueAdditiveCharacter F v = κ)
    (fun _ _ _ h ⟨F, ch, a, b, c, d, e, f, g⟩ => ⟨F, ch, a, b, c, d, e, h.trans f, g⟩) fun n => by
      obtain ⟨F, ch, a, b, c, d, e, f⟩ := ex n
      exact ⟨_, fun y => (F.ψ.map_nsmul_eq_pow _ _).symm.trans (by rw [card_nsmul_eq_zero', F.ψ.map_zero_eq_one]), F, ch, a, b, c, d, e, f, rfl⟩
  refine ⟨m₁,pi,κ,fun n => ?_⟩
  obtain ⟨F,ch,h,c,e,b,t,u,g⟩ := hκ n
  exact ⟨F,ch,h,by rw [e];exact hM,b,t,u,c,g⟩

end Modular

open Lean in
run_cmd do
  for name in [``Modular.frame_family] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
