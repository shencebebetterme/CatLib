/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:10:01 +08:00
-/
import integrations.gln.RationalCorrections
import Lean.Util.CollectAxioms

/-! # In large degrees all bounded base functions are homogeneous forms -/

noncomputable section
open Function Set ProjSpaceCech
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.Sections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {w : Fin (n+1) → K} {I J : Finset (Fin (n+1))}
variable {F : Type} [Field F] [Algebra k F] {v : Fin (n+1) → F}
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    {d m : ℕ} {i j : Fin (n+1)} {b c : F} {x : K}
open MvPolynomial Pieces

include hv hw in
theorem high_fin (k : Type) [Field k] [Algebra k K] [Algebra k F]
    (inj : Injective (aeval v : MvPolynomial (Fin (n+1)) k →ₐ[k] F)) (ij : i ≠ j) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ x : K, (∀ i, x / w i ^ d ∈ affine k w i) →
      x ∈ forms k w d := by
  let L := relations k hv hw
  obtain ⟨q,z⟩ := GradedModule.subsingleton_cohomology_shift_of_isFG L.graded
    (relations_fg v hv hw k)
  refine ⟨q.toNat,fun d hd x hx => ?_⟩
  have e : Subsingleton ((L.move d).graded.H 1) := z d (by omega) 1 le_rfl
  have chart (i) : ∃ b, Witness k v w i d b x := by
    obtain ⟨m,P,hP,eP⟩ := clear_coord hw (hx i)
    exact ⟨aeval v P / v i ^ m,m,P,hP,(div_mul_cancel₀ _ (pow_ne_zero m (hv i))).symm,eP⟩
  choose b hb using chart
  have u (s : Idx n 1) :
      ∃ y, (L.move d).value (Idx.img n s) y = b (s.1 0) - b (s.1 1) := by
    have mem (i) : s.1 i ∈ Idx.img n s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact witness_diff hv hw (mem 0) (mem 1) (hb _) (hb _)
  obtain ⟨a,ha⟩ := (L.move d).correct e b u
  have h (i) : Witness k v w i d a x := by
    have r := zero_witness (k := k) (d := d) (i := i) hv hw (ha i)
    simpa only [sub_add_cancel,zero_add] using r.add (hb i)
  exact (h i).form ij inj (h j) (hw i)

include hw in
theorem high_standard (k : Type) [Field k] [Algebra k K] (ij : i ≠ j) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ x : K, (∀ i, x / w i ^ d ∈ affine k w i) →
      x ∈ forms k w d := by
  let A := MvPolynomial (Fin (n+1)) k
  let F := FractionRing A
  let v (i : Fin (n+1)) := algebraMap A F (X i)
  have hv (i) : v i ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr (X_ne_zero i)
  have inj : Injective (aeval v : A →ₐ[k] F) := by
    have e : (aeval v : A →ₐ[k] F) = IsScalarTower.toAlgHom k A F := by
      ext i
      exact aeval_X _ _
    rw [e]
    exact IsFractionRing.injective A F
  exact high_fin hv hw k inj ij

/-- A high section on a projective subvariety comes from a form on ambient projective space. -/
theorem high (k : Type) [Field k] [Algebra k K] {I : Type} [Nonempty I] [Finite I]
    {w : I → K} (nz : ∀ i, w i ≠ 0) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ x : K, (∀ i, x / w i ^ d ∈ affine k w i) →
      x ∈ forms k w d := by
  let _ := Fintype.ofFinite I
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I × Bool))
  let e := (Fintype.equivFinOfCardEq h).symm
  let g := Prod.fst ∘ e
  obtain ⟨i⟩ := ‹Nonempty I›
  have onto : Surjective g := fun i => ⟨e.symm (i,true),by simp [g]⟩
  obtain ⟨N,hn⟩ := high_standard (w := w ∘ g) (fun i => nz _) k
    (show e.symm (i,true) ≠ e.symm (i,false) by simp)
  refine ⟨N,fun d hd x hx => ?_⟩
  have H := hn d hd x (fun j => by
    unfold affine
    change _ ∈ Algebra.adjoin k (range ((fun t => w t / w (g j)) ∘ g))
    rw [Set.range_comp,onto.range_eq,image_univ]
    exact hx _)
  rw [forms,Set.range_comp,onto.range_eq,image_univ] at H
  exact H

open Lean in
run_cmd do
  for name in [``high] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Sections
