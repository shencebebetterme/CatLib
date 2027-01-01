/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:14:28 +08:00
-/
import integrations.gln.CuspidalColumns

/-! # Lower-rank tests for the first spherical eigenvalue

Start with an arbitrary family at a common level. When some constant
term is nonzero, test the entire family of slices in the first variable.
The resulting functions in the second variable still have the same
level. This permits induction without a simultaneous eigenbasis.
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

variable {π : P k K → Kˣ}

def TestsInRank (ℓ : ℕ) [Fact ℓ.Prime] (π : P k K → Kˣ) (N : B.HDiv k K)
    (n : ℕ) : Prop :=
  ∀ (I : Type) (A : I → Fam k K n → ZMod ℓ), (∀ i, IsLeftRightInvariantOfLevel ⊤ N (A i)) →
    (∃ i g, IsAdelicFamily g ∧ A i g ≠ 0) → tested π N A

include f q in
theorem test_blocks {a b : ℕ} (hπ : ∀ v, B.IsUnif v (π v : K))
    (lo : TestsInRank ℓ π N a) (hi : TestsInRank ℓ π N b)
    {I : Type} {A : I → Fam k K (a+b) → ZMod ℓ}
    (h : ∀ i, IsLeftRightInvariantOfLevel ⊤ N (A i))
    {i : I} {g} (hg : IsAdelicFamily g)
    (nz : (average f q N a g).eval (A i) ≠ 0)
    {v₀ : P k K} (e : N v₀ = 0) : tested π N A := by
  obtain ⟨w,x,y,hw,hx,hy,bx⟩ := block_nonzero f q (h i) hg nz
  let B := blocks f q N a b w
  let D := Probe.slice (S := IsAdelicFamily) B A
  have l (z) : IsLeftRightInvariantOfLevel ⊤ N (D z) :=
    (block_levels f q (h z.1) hw e hx z.2.property).1
  obtain ⟨p,hp⟩ := lo _ D l ⟨(i,⟨y,hy⟩),x,hx,bx⟩
  have r (j) : IsLeftRightInvariantOfLevel ⊤ N (Probe.contract B p (A j)) := by
    refine ⟨(h j).1,fun d hd γ b₀ u hu => p.congr (fun t ht => ?_)⟩
    exact (block_levels f q (h j) hw e ht hy).2.2 d hd γ b₀ u hu
  obtain ⟨⟨j,z⟩,s⟩ := hp.1
  obtain ⟨p',hp'⟩ := hi _ (Probe.contract B p ∘ A) r ⟨j,z.val,z.property,s⟩
  refine ⟨Probe.pair B p p',Probe.detects_pair B A p p'
    (c := fun m => (Nat.card k : ZMod ℓ) ^ (b*m)) hp hp' ?_ ?_⟩
  · intro v _ z _
    obtain ⟨D',inst,d,_,w'⟩ := hecke_translates f (hπ v) b 1
    exact ⟨D',inst,fun j => z * d j,fun u => w' _ u z⟩
  · intro v hv j s t hs ht
    exact block_hecke f q (h j) hw hv (hπ v) hs ht

include f q in
theorem test_rank (hπ : ∀ v, B.IsUnif v (π v : K)) {v₀ : P k K} (e : N v₀ = 0)
    (pos : 0 < n) : TestsInRank ℓ π N n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I A h nz
  by_cases z : ∀ i a, 0 < a → a < n → ∀ g, IsAdelicFamily g →
      (average f q N a g).eval (A i) = 0
  · exact tested_cusp f q hπ pos (fun i => cusp_of_averages f q (h i) (z i)) nz
  push Not at z
  obtain ⟨i,a,p,l,g,hg,nz'⟩ := z
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l.le
  exact test_blocks f q hπ (ih a l p) (ih b (by omega) (by omega)) h hg nz' e

end Modular

open Lean in
run_cmd do
  for name in [``Modular.test_blocks, ``Modular.test_rank] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
