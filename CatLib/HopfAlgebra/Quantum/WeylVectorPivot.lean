/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:43:24 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.Weights
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import CatLib.HopfAlgebra.Quantum.HighestTensorWeight
public import CatLib.HopfAlgebra.Quantum.TorusPivot
public import CatLib.HopfAlgebra.FiniteModuleRep.Pivot

/-! # The positive-root word for the square of the antipode -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open RootPairing CatLib.LieTheory
variable {k I M N : Type*} [Field k] [Fintype I] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing I ℝ M N) [P.IsReduced] [P.IsCrystallographic]
    (b : P.Base)
omit [P.IsReduced] in
theorem exists_twoRhoWord : ∃ w : List b.support,
    (w.map (fun i ↦ P.root i.val)).sum = (2 : ℝ) • weylVector P b := by
  classical
  have pp (s : Finset I) (hs : ∀ i ∈ s, b.IsPos i) :
      ∃ w : List b.support, (w.map (fun i ↦ P.root i.val)).sum = ∑ i ∈ s, P.root i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | @insert i s hi ih =>
      obtain ⟨w, hw⟩ := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      obtain ⟨n,f,mem,eq,_⟩ := b.exists_eq_sum_and_forall_sum_mem_of_isPos (hs i (Finset.mem_insert_self ..))
      let a := List.ofFn fun j : Fin n ↦ (⟨f j, mem (Set.mem_range_self _)⟩ : b.support)
      refine ⟨a ++ w, ?_⟩
      rw [List.map_append, List.sum_append, hw, Finset.sum_insert hi, eq]
      simp [a, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]
  obtain ⟨w,hw⟩ := pp (Finset.univ.filter b.IsPos) (fun _ h ↦ (Finset.mem_filter.mp h).2)
  exact ⟨w, by simpa [weylVector, smul_smul] using hw⟩
theorem wordPairing_twoRho (D : Datum k b.support) (hA : ∀ i j, D.A j i = b.cartanMatrix i j)
    {w : List b.support} (hw : (w.map fun i ↦ P.root i.val).sum = (2 : ℝ) • weylVector P b) (j : b.support) :
    wordPairing D w j = (D.d j : ℤ)*2 := by
  have sum (l : List b.support) :
      (wordPairing D l j : ℝ) = (D.d j : ℝ) * P.coroot' j (l.map (fun i ↦ P.root i.val)).sum := by
    induction l with
    | nil => simp [wordPairing]
    | cons i w ih =>
      change (((D.d i : ℤ) * D.A i j + wordPairing D w j : ℤ) : ℝ) = _
      rw [D.symm, hA i j, Int.cast_add, Int.cast_mul, ih]
      simp only [List.map_cons, List.sum_cons, map_add, mul_add, P.coroot_root_eq_pairing]
      congr 1
      exact congrArg (fun z : ℝ ↦ ((D.d j : ℕ) : ℝ) * z) (b.algebraMap_cartanMatrixIn_apply ℤ i j)
  have zz := sum w
  rw [hw, map_smul, coroot_weylVector P b j.property, smul_eq_mul, mul_one] at zz
  exact_mod_cast zz
omit [Fintype I] [P.IsReduced] [P.IsCrystallographic] in
theorem groupLike_torusWord (D : Datum k b.support) (w : List b.support) : IsGroupLikeElem k (torusWord D w).val := by
  induction w with
  | nil => exact IsGroupLikeElem.one
  | cons i w ih => exact (isGroupLike_K D i).mul ih
theorem antipode_sq_twoRho (D : Datum k b.support) (hA : ∀ i j, D.A j i = b.cartanMatrix i j) :
    ∃ w : List b.support, (w.map fun i ↦ P.root i.val).sum = (2 : ℝ) • weylVector P b ∧
      ∀ a : U D, HopfAlgebra.antipode k (HopfAlgebra.antipode k a) =
        (torusWord D w).val * a * (torusWord D w).inv := by
  obtain ⟨w,hw⟩ := exists_twoRhoWord P b
  exact ⟨w,hw,antipode_sq_of_wordPairing D w (wordPairing_twoRho P b D hA hw)⟩
/-- The vector-space identification with the double dual becomes a monoidal natural
isomorphism on finite-dimensional quantum-group modules after acting by q^(2ρ). -/
theorem exists_twoRho_pivotal (D : Datum k b.support) (hA : ∀ i j, D.A j i = b.cartanMatrix i j) :
    ∃ w : List b.support, (w.map fun i ↦ P.root i.val).sum = (2 : ℝ) • weylVector P b ∧
      ∃ s : PivotalStructure (FiniteModuleRep k (U D)), ∀ (X : FiniteModuleRep k (U D)) (x : X.V),
        (s.iso.hom.app X).hom.hom x = Module.evalEquiv k X.V (X.ρ (torusWord D w).val x) := by
  obtain ⟨w,hw,conjugates⟩ := antipode_sq_twoRho P b D hA
  let g := groupLike_torusWord P b D w
  exact ⟨w, hw, FiniteModuleRep.pivotalOfGroupLike _ conjugates g,
    FiniteModuleRep.pivotalOfGroupLike_apply _ conjugates g⟩

/-- Each toral factor acts on a weight vector by its simple-root contribution
to the exponent, so a word acts by their sum. -/
theorem torusWord_on_weight {ι : Type*} (D : Datum k ι) (X : FiniteModuleRep k (U D))
    {χ : ι → ℤ} {x : X.V} (hx : HasWeight D X χ x) (w : List ι) :
    X.ρ (torusWord D w).val x = weight D.q ((w.map fun i => (D.d i : ℤ) * χ i).sum) • x := by
  induction w with
  | nil => simp [torusWord, weight]
  | cons i w ih =>
    change X.ρ (K D i * (torusWord D w).val) x =
      weight D.q ((D.d i : ℤ) * χ i + _) • x
    rw [map_mul, Module.End.mul_apply, ih, map_smul, hx i, smul_smul, weight_add, mul_comm]
    have qi : weight (D.param i) (χ i) = weight D.q ((D.d i : ℤ) * χ i) := by
      unfold weight Datum.param
      rw [← zpow_natCast, zpow_mul]
    rw [qi]
    rfl

omit [P.IsReduced] [P.IsCrystallographic] in
/-- The exponent of the pivot on a weight vector is precisely the pairing of
its weight with twice the Weyl vector. The simple-root evaluations fix the
normalization of the weight functional. -/
theorem twoRho_on_weight (D : Datum k b.support) (X : FiniteModuleRep k (U D))
    {χ : b.support → ℤ} {x : X.V} (hx : HasWeight D X χ x)
    (wt : M →ₗ[ℝ] ℝ) (labels : ∀ i : b.support, wt (P.root i.val) = (D.d i : ℝ) * (χ i : ℝ))
    {w : List b.support} (hw : (w.map (fun i => P.root i.val)).sum = (2 : ℝ) • weylVector P b) :
    ∃ e : ℤ, (e : ℝ) = wt ((2 : ℝ) • weylVector P b) ∧
      X.ρ (torusWord D w).val x = weight D.q e • x := by
  refine ⟨_, ?_, torusWord_on_weight D X hx w⟩
  rw [← hw]
  clear hw
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      map_add, labels]
    exact congrArg (_ + ·) ih

end CatLib.QuantumGroup
