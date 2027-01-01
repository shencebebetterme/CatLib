/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:12:37 +08:00
-/
import integrations.gln.ConstantTermBlocks

/-! # The first spherical operator on a reduced constant term

Both the finite translates and the parabolic averages admit a common
characteristic-zero calculation. Reduction is compatible with the
identity term in each factor and with the two degree-one terms.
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

variable {v : P k K} {t : Kˣ}

include f in
theorem hecke_zero_outer (ht : B.IsUnif v (t : K)) (e : N v = 0)
    {F : Fam k K a → Fam k K b → E}
    (h : ∀ z, IsAdelicFamily z → IsLeftRightInvariantOfLevel ⊤ N (fun s => F s z))
    (hx : IsAdelicFamily x) (hy : IsAdelicFamily y) :
    IntegralCosetSum v t 0 (fun s => IntegralCosetSum v t 1 (F s) y) x =
      IntegralCosetSum v t 1 (F x) y := by
  apply hecke_zero _ e t hx
  obtain ⟨D,_,a,p,r⟩ := hecke_translates f ht b 1
  refine ⟨(h y hy).1,fun g hg γ z c hc => ?_⟩
  simp only
  rw [r,r]
  exact Finset.sum_congr rfl fun i _ => (h _ (ad_mul hy (p i).1)).2 g hg γ z c hc

include f in
theorem hecke_zero_inner (ht : B.IsUnif v (t : K)) (e : N v = 0)
    {F : Fam k K a → Fam k K b → E}
    (h : ∀ z, IsAdelicFamily z → IsLeftRightInvariantOfLevel ⊤ N (F z))
    (hx : IsAdelicFamily x) (hy : IsAdelicFamily y) :
    IntegralCosetSum v t 1 (fun s => IntegralCosetSum v t 0 (F s) y) x =
      IntegralCosetSum v t 1 (fun s => F s y) x := by
  obtain ⟨D,_,a,p,r⟩ := hecke_translates f ht a 1
  rw [r,r]
  exact Finset.sum_congr rfl fun i _ => hecke_zero (h _ (ad_mul hx (p i).1)) e t hy

include f q in
theorem block_hecke (h : IsLeftRightInvariantOfLevel ⊤ N u)
    (hw : IsInPrincipalCongruenceLevel 0 w) (e : N v = 0) (ht : B.IsUnif v (t : K))
    (hx : IsAdelicFamily x) (hy : IsAdelicFamily y) :
    (blocks f q N a b w x y).eval (IntegralCosetSum v t 1 u) =
      (Nat.card k : ZMod ℓ) ^ (b * v.deg) *
        IntegralCosetSum v t 1 (fun s => (blocks f q N a b w s y).eval u) x +
      IntegralCosetSum v t 1 (fun z => (blocks f q N a b w x z).eval u) y := by
  obtain ⟨gen,K₀,om,ψ,fr⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) f
  obtain ⟨_,_,_,d⟩ := block_formula k K ℂ gen K₀ om ψ a fr b N (liftForm u) v t 1
    x y w (lift_level h) e ht hx hy hw
  let A (s z) := ct a (liftForm u) (bd s z * w)
  let M (s z) := (blocks f q N a b w s z).eval u
  have r (s z) (p : IsAdelicFamily s) (l : IsAdelicFamily z) :
      RationalResidue (A s z) (M s z) :=
    average_lift f q h a (block_adelic f hw p l)
  have z := average_residue f q (hecke_level (lift_level h) e t 1)
    (w := IntegralCosetSum v t 1 u) (fun _ g => hecke_residue f ht
      (fun i _ => RationalResidue.lift (u i)) g 1) a (block_adelic f hw hx hy)
  have bres (m : ℕ) : RationalResidue
      (IntegralCosetSum v t m (fun s => IntegralCosetSum v t (1-m) (A s) y) x)
      (IntegralCosetSum v t m (fun s => IntegralCosetSum v t (1-m) (M s) y) x) :=
    hecke_residue f ht (fun s p => hecke_residue f ht (fun l g => r s l p g) hy _) hx _
  have both := RationalResidue.sum (Finset.range 2) fun m _ =>
    ((RationalResidue.nat (ℓ := ℓ) (Nat.card k)).pow (b * v.deg * m)).mul (bres m)
  rw [d] at z
  have hs := z.unique both
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,mul_zero,pow_zero,one_mul,
    tsub_zero,tsub_self,mul_one] at hs
  rw [hecke_zero_outer f ht e (F := M)
    (fun _ p => (block_levels f q h hw e hx p).1) hx hy,
    hecke_zero_inner f ht e (F := M)
    (fun _ p => (block_levels f q h hw e p hy).2) hx hy] at hs
  exact hs.trans (add_comm _ _)

end Modular

open Lean in
run_cmd do
  for name in [``Modular.block_hecke] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
