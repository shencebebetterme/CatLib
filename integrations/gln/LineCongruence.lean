/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:43:06 +08:00
-/
import integrations.gln.BoundedSystem

/-! # Uniform congruence on rational points of a polynomial line -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Set Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000
namespace TameLine
open External.Companion.Affine External.Companion.Affine.NormalExtension
variable {J k V : Type} [Field k] [Finite k] [Finite J] {A : ProfiniteGrp.{0}}
    {M : NormalExtension (MvPolynomial J k)} {π : M.G →* A} {D : MvPolynomial J k}
    {t p ℓ n : ℕ} [Fact t.Prime] [CharP k t] [Fact p.Prime] [Fact ℓ.Prime]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ A V} {S : Set (PadicAlgCl ℓ)} {δ : ℝ}
open Polynomial RatFuncValuations External.Companion.Evaluation
variable {B I F K : Type} [Field F] [Finite F] [CharP F t]
    [Field K] [Algebra F K] [IsAlgClosed K] [CharP K t] [Algebra.IsAlgebraic F K]
    [Finite B] [Finite I] {a : I → F} {b : B → F} {φ : K ≃+* K}
    {Y : MvPolynomial J k →+* F[X]}

def reading (π : M.G →* A) (ρ : Representation ℂ A V) (x : MvPolynomial J k →+* F) :=
  character ρ (π (M.atPoint x).g)⁻¹

variable (T : System t D π κ ι ρ S)

include T in
theorem System.line (ind : Index V ι S δ n) (nz : Y D ≠ 0)
    (cover : Covers K b (Y D)) (power : ∀ x, φ x = x ^ Nat.card F)
    (ctrl : Control t n (centers (algebraMap F K ∘ b)) (algebraMap F K ∘ a) φ.toRingHom)
    (inj : Function.Injective a) (avoid : ∀ i j, a i ≠ b j)
    (size : sampleBound t n B < Nat.card I) (i j : I) :
    dist (ι (reading π ρ (fiberAt Y (a i)))) (ι (reading π ρ (fiberAt Y (a j)))) ≤ δ := by
  have ok (s : I) : fiberAt Y (a s) D ≠ 0 := by
    intro e
    have h : aeval (algebraMap F K (a s)) (Y D) = 0 := by
      rw [aeval_algebraMap_apply_eq_algebraMap_eval,show (Y D).eval (a s) = 0 from e,map_zero]
    obtain ⟨l,k⟩ := cover _ h
    exact avoid s l ((algebraMap F K).injective k)
  obtain ⟨C⟩ := T.un.specialize T.cont (genericLine Y) (nonzero (Y := Y) (D := D) nz) (Cl (RatFunc F))
  obtain ⟨τ,c,u,h,e⟩ := T.companion (F := F) (L := RatFunc F) (x := genericLine Y) RatFuncLinearPrimes.isFunField (nonzero (Y := Y) (D := D) nz) C
  have : CompactSpace (GK (RatFunc F)) := absoluteGaloisCompact_holds _
  obtain ⟨N,l,ker,act⟩ := ind τ c u
  obtain ⟨r,away,orders⟩ := CurveMap.tame_quotient (F := F) (Fact.out : t.Prime) N
    (fun v g m a => ker g (h v g m a))
  have data : Tame N b r := by
    constructor
    · intro W ne g hg
      obtain ⟨v,hw⟩ := place_below ne
      exact orders v g ⟨W,hw,hg⟩
    intro W ne x m g hg
    obtain ⟨v,hw⟩ := finite_place ne x
    have y := good (Y := Y) (D := D) (cover.outside (t := t) (u := v) hw m)
    exact ker g ((e (pl (some v)) y).1 g ⟨W,hw,hg⟩)
  obtain ⟨g,fr,eq⟩ := data.classes (p := t) (K := K) (a := a) (φ := φ) away power ctrl inj avoid size l
  have char (s : I) : reading π ρ (fiberAt Y (a s)) = character τ (g s) :=
    (character_conj ρ (specialization (t := t) (Y := Y) C T.un (a s) (ok s) (g s) (fr s))).symm.trans
      (character_of_charpoly (ρ := pull ρ C.map) (τ := τ) (x := g s) ((e _ (good_at (Y := Y) (D := D) (ok s))).2 _ (fr s)))
  rw [char i,char j]
  exact act (g i) (g j) (eq i j)

open Lean in
run_cmd do
  for name in [``System.line, ``System.companion, ``index_exists] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"


end TameLine
end CatLib.Frobenius.Gln
