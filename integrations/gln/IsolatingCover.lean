/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:58:10 +08:00
-/
import integrations.gln.KummerDepth

/-! # A finite quotient isolating one puncture

Intersect the open normal subgroups from the two-place constructions. Inertia is still trivial at the chosen puncture and its order exceeds a prescribed bound at all the other punctures.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

namespace Branch
open InertiaGroupOfValuation PuncturedLineFrobeniusOrbits
variable {m p : ℕ}

variable {l : ℕ} [Fact l.Prime]

theorem isolate (h : IsFunctionFieldCharPrimeToEll l p ka K) (v : P ka K)
    (S : Finset (P ka K)) (b : ℕ) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (f : GK K →* F),
      IsOpen (f.ker : Set (GK K)) ∧
      (∀ s : ClosureValuationSubring K, below s = v.val → InertiaGroupAt s ≤ f.ker) ∧
      ∀ w ∈ S, w ≠ v → ∃ s : ClosureValuationSubring K, below s = w.val ∧
        b < Nat.card ((InertiaGroupAt s).map f) := by
  have : CharP ka p := h.2.2.2.1
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  let T := S.erase v
  choose s e using (fun w : T => show ∃ s : ClosureValuationSubring K, below s = w.val.val by
    obtain ⟨s,a,_⟩ := CongruenceComparison.fx h w.val
    exact ⟨s,a⟩)
  choose U un bound using (fun w : T =>
    separate h.2.2.2.2 h.1 (V := v) (W := w.val) (Finset.mem_erase.mp w.2).1.symm (e w) b)
  let N := Finset.univ.inf fun i => (U i).toSubgroup
  have o : IsOpen (N : Set (GK K)) ∧ N.Normal := by
    unfold N
    induction (Finset.univ : Finset T) using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      exact ⟨isOpen_univ,inferInstance⟩
    | @insert i P n ih =>
      rw [Finset.inf_insert]
      have := ih.2
      exact ⟨(U i).isOpen.inter ih.1,inferInstance⟩
  have : N.Normal := o.2
  have : Finite (GK K ⧸ N) := Subgroup.quotient_finite_of_isOpen N o.1
  let f := QuotientGroup.mk' N
  have k : f.ker = N := QuotientGroup.ker_mk' _
  refine ⟨_,inferInstance,inferInstance,f,by rw [k]; exact o.1,?_,?_⟩
  · intro y hy
    rw [k]
    exact Finset.le_inf (fun i _ => un i _ hy)
  intro w hw ne
  let i : T := ⟨w,Finset.mem_erase.mpr ⟨ne,hw⟩⟩
  refine ⟨s i,e i,bound i _ Nat.card_pos ?_⟩
  intro g hg
  have a := ((InertiaGroupAt (s i)).map f).orderOf_dvd_natCard
    (show f g ∈ _ from Subgroup.mem_map.mpr ⟨_,hg,rfl⟩)
  have r : N ≤ (U i).toSubgroup := Finset.inf_le (Finset.mem_univ i)
  apply r
  apply k.le
  rw [MonoidHom.mem_ker,map_pow]
  exact orderOf_dvd_iff_pow_eq_one.mp a

end Branch

open Lean in
run_cmd do
  for name in [``Branch.isolate] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
