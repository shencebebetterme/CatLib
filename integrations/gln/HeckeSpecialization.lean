/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:38:07 +08:00
-/
import integrations.gln.MirabolicDescent

/-! # Specializing adelic Hecke equations through an arbitrary coefficient ring

Both sides are sums over the same finite set of translates.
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

variable {L : Type} [Field L]

/-- We allow a proper subring because the characteristic may change. -/
structure Specialization (L E : Type) [Field L] [Field E] where
  O : Subring L
  map : O →+* E

namespace Specialization
variable (s : Specialization L E)

def val (x : L) : E := if h : x ∈ s.O then s.map ⟨x,h⟩ else 0

def relates (x : L) (a : E) : Prop := x ∈ s.O ∧ s.val x = a

def equal (x y : L) : Prop := x ∈ s.O ∧ y ∈ s.O ∧ s.val x = s.val y

variable {s} {x y : L} {a b : E}
theorem apply {x : L} (h : x ∈ s.O) : s.val x = s.map ⟨x,h⟩ :=
  dite_eq_left h

theorem zero : s.relates 0 0 :=
  ⟨s.O.zero_mem,by rw [apply s.O.zero_mem]; exact s.map.map_zero⟩

theorem one : s.relates 1 1 :=
  ⟨s.O.one_mem,by rw [apply s.O.one_mem]; exact s.map.map_one⟩

theorem relates.add (h : s.relates x a) (t : s.relates y b) : s.relates (x+y) (a+b) :=
  ⟨s.O.add_mem h.1 t.1,by
    rw [← h.2,← t.2,apply h.1,apply t.1,apply (s.O.add_mem h.1 t.1)]
    exact s.map.map_add ⟨x,h.1⟩ ⟨y,t.1⟩⟩

theorem relates.mul (h : s.relates x a) (t : s.relates y b) : s.relates (x*y) (a*b) :=
  ⟨s.O.mul_mem h.1 t.1,by
    rw [← h.2,← t.2,apply h.1,apply t.1,apply (s.O.mul_mem h.1 t.1)]
    exact s.map.map_mul ⟨x,h.1⟩ ⟨y,t.1⟩⟩

theorem relates.pow (h : s.relates x a) (n : ℕ) : s.relates (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum {I : Type*} (u : Finset I) {f : I → L} {g : I → E}
    (h : ∀ i ∈ u, s.relates (f i) (g i)) : s.relates (∑ i ∈ u, f i) (∑ i ∈ u, g i) := by
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (s := s))
  | @insert i u hi t =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (t fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem equal.scale (h : s.equal x y) {c : L} (t : c ∈ s.O) :
    s.equal (c*x) (c*y) := by
  have u : s.relates c (s.val c) := ⟨t,rfl⟩
  have v := u.mul (show s.relates x (s.val y) from ⟨h.1,h.2.2⟩)
  have w := u.mul (show s.relates y (s.val y) from ⟨h.2.1,rfl⟩)
  exact ⟨v.1,w.1,v.2.trans w.2.symm⟩

theorem hecke [Finite k] (f : B.IsFunField k K)
    {v : P k K} {φ : Fam k K n → L} {ψ : Fam k K n → E} {d : ℕ}
    (tr : ∀ g, IsAdelicFamily g → s.relates (φ g) (ψ g)) (h : HeckeAt φ v d x)
    (y : s.relates x a) : HeckeAt ψ v d a := by
  intro t ht g hg
  let u := Units.mk0 t (ne_zero_of_isUniformizer ht)
  obtain ⟨D,_,w,hw,q⟩ := hecke_translates f (t := u) ht n d
  have e := sum Finset.univ fun (i : D) _ => tr _ (ad_mul hg (hw i).1)
  rw [← q L φ g,← q E ψ g] at e
  have e' : IntegralCosetSum v (u:K) d φ g = x * φ g := h t ht g hg
  rw [e'] at e
  exact e.2.symm.trans (y.mul (tr g hg)).2

end Specialization

end Modular

open Lean in
run_cmd do
  for name in [``Modular.Specialization.hecke, ``Modular.Specialization.equal.scale] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
