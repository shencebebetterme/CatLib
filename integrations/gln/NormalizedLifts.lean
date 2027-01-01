/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:02:59 +08:00
-/
import integrations.gln.CompatiblePlace

/-! # Lifting Satake parameters with determinant one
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

theorem Specialization.multiset_prod {M : Multiset L} (h : ∀ x ∈ M, x ∈ s.O) :
    s.relates M.prod (M.map s.val).prod := by
  induction M using Multiset.induction_on with
  | empty => simpa using (one (s := s))
  | @cons x M ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    exact relates.mul ⟨h _ (Multiset.mem_cons_self _ _),rfl⟩
      (ih fun y hy => h _ (Multiset.mem_cons_of_mem hy))

/-- Lift an arbitrary multiset and correct its determinant by the
additional one-dimensional summand. -/
theorem normalized_lifts (P : Place s) (M : Multiset E) (d : E)
    (u : (d ::ₘ M).prod = 1) :
    ∃ W : Multiset L, (∀ x ∈ W, x ∈ s.O) ∧ W.prod = 1 ∧ W.map s.val = d ::ₘ M := by
  choose t l using P.onto
  let W := M.map t
  have h : ∀ x ∈ W, x ∈ s.O := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hx
    exact (l y).1
  have e : W.map s.val = M := by
    rw [show W = M.map t from rfl,Multiset.map_map,show s.val ∘ t = id from funext fun y => (l y).2]
    simp
  have q := Specialization.multiset_prod h
  rw [e] at q
  rw [Multiset.prod_cons] at u
  have nz := right_ne_zero_of_mul (u.symm ▸ (one_ne_zero : (1:E) ≠ 0) : d * M.prod ≠ 0)
  have j := P.units _ q.1 (q.2.symm ▸ nz)
  have g : W.prod ≠ 0 := fun z => nz (q.2.symm.trans (by rw [z,s.val_zero]))
  have f := (show s.relates W.prod⁻¹ (s.val W.prod⁻¹) from ⟨j,rfl⟩).mul q
  rw [inv_mul_cancel₀ g] at f
  have r := mul_right_cancel₀ nz (f.2.symm.trans ((s.val_one).trans u.symm))
  refine ⟨W.prod⁻¹ ::ₘ W,?_,by rw [Multiset.prod_cons,inv_mul_cancel₀ g],?_⟩
  · intro x hx
    obtain rfl | hw := Multiset.mem_cons.mp hx
    · exact j
    exact h _ hw
  rw [Multiset.map_cons,r,e]

end Modular

open Lean in
run_cmd do
  for name in [``Modular.Specialization.multiset_prod, ``Modular.normalized_lifts] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
