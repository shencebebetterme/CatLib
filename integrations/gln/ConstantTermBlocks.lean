/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:11:59 +08:00
-/
import integrations.gln.VanishingAverages

/-! # Nonzero constant terms in two smaller ranks

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). We apply the block decomposition of
AutomorphicForms/CuspidalSupport/Relation.lean before reduction and
carry the nonvanishing and both level conditions to the prime field.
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

variable [Finite k] (f : B.IsFunField k K) (q : (Nat.card k : ZMod ℓ) ≠ 0)
variable {a b : ℕ} {w : Fam k K (a+b)}
    {u : Fam k K (a+b) → ZMod ℓ} {x : Fam k K a} {y : Fam k K b}

include f in
theorem block_adelic (hw : IsInPrincipalCongruenceLevel 0 w)
    (hx : IsAdelicFamily x) (hy : IsAdelicFamily y) : IsAdelicFamily (bd x y * w) := by
  obtain ⟨gen,K₀,om,ψ,fr⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) f
  have hB := blockDiagonal_properties_holds k K ℂ gen K₀ om ψ a fr b x 1 y 1
  exact ad_mul (hB.2.1.mpr ⟨hx,hy⟩) (isAdelicFamily_of_mem_level hw)

def blocks (N : B.HDiv k K) (a b : ℕ) (w : Fam k K (a+b)) :
    Probe.MatrixOf (ZMod ℓ) (Fam k K (a+b)) (Fam k K a) (Fam k K b) IsAdelicFamily :=
  fun x y => average f q N a (bd x y * w)

include f q in
theorem block_nonzero (h : IsLeftRightInvariantOfLevel ⊤ N u) {g}
    (hg : IsAdelicFamily g) (nz : (average f q N a g).eval u ≠ 0) :
    ∃ (w : Fam k K (a+b)) (x : Fam k K a) (y : Fam k K b),
      IsInPrincipalCongruenceLevel 0 w ∧ IsAdelicFamily x ∧ IsAdelicFamily y ∧
      (blocks f q N a b w x y).eval u ≠ 0 := by
  obtain ⟨gen,K₀,om,ψ,fr⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) f
  have hB := blockDiagonal_properties_holds k K ℂ gen K₀ om ψ a fr b 1 1 1 1
  obtain ⟨z,x,y,w,hz,hx,hy,hw,e⟩ := hB.2.2.2.2 g hg
  have t := block_adelic f hw hx hy
  have v := ((cuspForm_properties_holds k K ℂ gen K₀ om ψ _ fr N (liftForm u)).2 a).2
    _ z (au_mono_subgroup (lift_level h) le_top) t hz
  have r := average_lift f q h a hg
  rw [e,mul_assoc,v.2.2] at r
  have l := average_lift f q h a t
  exact ⟨w,x,y,hw,hx,hy,(l.unique r).trans_ne (by rwa [← mul_assoc,← e])⟩

theorem block_formula : ConstantTermHeckeFormula :=
  hecke_constant_term_of_parts adelic_group_properties_holds cuspFormsGLn_auxiliary_holds
    Lo.zMu_holds blockDiagonal_properties_holds cuspForm_properties_holds
    adelicFourier_mean_holds adelicFourier_mean_variant_holds Lo.iwasawa_holds

include f in
theorem adelic_level {x : Fam k K n} (hx : IsAdelicFamily x) (γ : GL (Fin n) K)
    {h : Fam k K n} (hh : IsInPrincipalCongruenceLevel N h) :
    IsAdelicFamily (cst γ * x * h) :=
  ad_mul (ad_mul (isAdelicFamily_const_and_isDeg_zero (base_holds k K f) γ).1 hx)
    (isAdelicFamily_of_mem_level hh)

include f q in
theorem block_levels (h : IsLeftRightInvariantOfLevel ⊤ N u)
    (hw : IsInPrincipalCongruenceLevel 0 w) {v : P k K} (e : N v = 0)
    (hx : IsAdelicFamily x) (hy : IsAdelicFamily y) :
    IsLeftRightInvariantOfLevel ⊤ N (fun s => (blocks f q N a b w s y).eval u) ∧
    IsLeftRightInvariantOfLevel ⊤ N (fun s => (blocks f q N a b w x s).eval u) := by
  obtain ⟨gen,K₀,om,ψ,fr⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) f
  obtain ⟨t,ht⟩ := (base_holds k K f).1 v
  obtain ⟨A,B',_⟩ := block_formula k K ℂ gen K₀ om ψ a fr b N (liftForm u) v t 1
    x y w (lift_level h) e ht hx hy hw
  refine ⟨⟨h.1,fun s hs γ z r hr => ?_⟩,⟨h.1,fun s hs γ z r hr => ?_⟩⟩
  · have d := average_lift f q h a (block_adelic f hw (adelic_level f hs γ hr) hy)
    have b := A.2 s hs γ z r hr
    simp only at b
    rw [b] at d
    exact d.unique (average_lift f q h a (block_adelic f hw hs hy))
  · have d := average_lift f q h a (block_adelic f hw hx (adelic_level f hs γ hr))
    have b := B'.2 s hs γ z r hr
    simp only at b
    rw [b] at d
    exact d.unique (average_lift f q h a (block_adelic f hw hx hs))

end Modular

open Lean in
run_cmd do
  for name in [``Modular.block_adelic, ``Modular.block_nonzero, ``Modular.block_formula,
      ``Modular.block_levels] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
