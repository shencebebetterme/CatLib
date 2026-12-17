/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:48:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TotalDegreeObstruction
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic.FinCases

/-! # The diagonal braid quotient in Example 3.2

For a diagonal letter of charge i the label is (i, −i). Include the
scalar of both crossings in every Artin relation. Counting letters
identifies the resulting quotient with the monomial model used for
the Hochschild obstruction. Concatenation adds exponent triples.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TotalDegree
open Finsupp
set_option maxHeartbeats 600000

abbrev Word := List (Fin 3)

def content (w : Word) : Exp := (w.count 0, w.count 1, w.count 2)

theorem content_append (u v : Word) : content (u ++ v) = content u + content v := by
  simp [content]

theorem content_eq_perm (u v : Word) : content u = content v ↔ u.Perm v := by
  rw [List.perm_iff_count]
  constructor
  · intro h i
    simp only [content,Prod.mk.injEq] at h
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact Prod.ext (h _) (Prod.ext (h _) (h _))

def ordered (x : Exp) : Word :=
  List.replicate x.1 0 ++ List.replicate x.2.1 1 ++ List.replicate x.2.2 2

theorem content_ordered (x : Exp) : content (ordered x) = x := by
  simp [ordered,content,List.count_replicate]

def diagonalScalar (ζ : ℂ) (i j : Fin 3) : ℂ :=
  let a : ZMod 3 := i.val
  let d : ZMod 3 := j.val
  ζ ^ (crossing a d - crossing (-d) (-a)).val

theorem diagonalScalar_one (ζ : ℂ) (i j : Fin 3) : diagonalScalar ζ i j = 1 := by
  simp [diagonalScalar,charge_data.2.2.2.2.2]

/-- Differences between a word and its image under a positive braid generator. -/
def relations (ζ : ℂ) : Submodule ℂ (Chain Word) :=
  Submodule.span ℂ {x | ∃ (u v : Word) (i j : Fin 3),
    x = b (u ++ i :: j :: v) - diagonalScalar ζ i j • b (u ++ j :: i :: v)}

theorem perm_difference (ζ : ℂ) {w v : Word} (h : w.Perm v) (u : Word) :
    b (u ++ w) - b (u ++ v) ∈ relations ζ := by
  induction h generalizing u with
  | nil => simp
  | cons i _ ih => simpa using ih (u ++ [i])
  | swap i j v =>
    apply Submodule.subset_span
    exact ⟨u,v,j,i,by rw [diagonalScalar_one,one_smul]⟩
  | trans _ _ ih₁ ih₂ =>
    simpa only [sub_add_sub_cancel] using (relations ζ).add_mem (ih₁ u) (ih₂ u)

def toMonomial : Chain Word →ₗ[ℂ] Chain Exp := Finsupp.lift _ ℂ _ (fun w => b (content w))
def toWord : Chain Exp →ₗ[ℂ] Chain Word := Finsupp.lift _ ℂ _ (fun x => b (ordered x))

theorem toMonomial_surjective : Function.Surjective toMonomial := by
  have e : toMonomial.comp toWord = LinearMap.id := by
    apply (Finsupp.lift (Chain Exp) ℂ Exp).symm.injective
    funext x
    change toMonomial (toWord (b x)) = b x
    rw [toWord,on_basis,toMonomial,on_basis,content_ordered]
  exact fun x => ⟨toWord x,LinearMap.congr_fun e x⟩

theorem relations_eq_ker (ζ : ℂ) : relations ζ = LinearMap.ker toMonomial := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,v,i,j,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [diagonalScalar_one,one_smul,map_sub,sub_eq_zero,toMonomial,
      on_basis,on_basis]
    exact congrArg b ((content_eq_perm _ _).mpr ((List.Perm.swap j i v).append_left u))
  · have h : (relations ζ).mkQ = (relations ζ).mkQ.comp (toWord.comp toMonomial) := by
      apply (Finsupp.lift _ ℂ Word).symm.injective
      funext x
      change (relations ζ).mkQ (b x) = (relations ζ).mkQ (toWord (toMonomial (b x)))
      rw [toMonomial,on_basis,toWord,on_basis,← sub_eq_zero,← map_sub,
        ← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact perm_difference ζ ((content_eq_perm _ _).mp (content_ordered (content x)).symm) []
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero (relations ζ)).mp
    change (relations ζ).mkQ x = 0
    rw [h,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero,map_zero]

/-- Monomial basis of the full diagonal braid quotient, in every degree. -/
def monomialEquiv (ζ : ℂ) : (Chain Word ⧸ relations ζ) ≃ₗ[ℂ] Chain Exp :=
  (Submodule.quotEquivOfEq _ _ (relations_eq_ker ζ)).trans
    (toMonomial.quotKerEquivOfSurjective toMonomial_surjective)

theorem monomialEquiv_word (ζ : ℂ) (w : Word) :
    monomialEquiv ζ ((relations ζ).mkQ (b w)) = b (content w) := by
  change toMonomial (b w) = _
  exact on_basis _ _

theorem monomialEquiv_mul (ζ : ℂ) (u v : Word) :
    monomialEquiv ζ ((relations ζ).mkQ (b (u ++ v))) = b (content u + content v) := by
  rw [monomialEquiv_word,content_append]

/-- The charge read from the word is the charge of its monomial. -/
def charge (w : Word) : ZMod 3 := (w.map fun i => (i.val : ZMod 3)).sum

theorem charge_content (w : Word) :
    charge w = ((content w).2.1 : ZMod 3) + 2 * (content w).2.2 := by
  induction w with
  | nil => simp [charge, content]
  | cons i w ih =>
    change (i.val : ZMod 3) + charge w = _
    rw [ih]
    fin_cases i <;> simp [content] <;> ring

/-- Taking charge zero selects exactly the monomial basis of the invariant ring. -/
theorem invariant_basis (ζ : ℂ) :
    {v | ∃ w : Word, charge w = 0 ∧ monomialEquiv ζ ((relations ζ).mkQ (b w)) = v} =
      {v | ∃ x : Exp, neutral x ∧ b x = v} := by
  ext v
  constructor
  · rintro ⟨w,h,rfl⟩
    exact ⟨content w, (neutral_iff _).mpr ((charge_content w).symm.trans h),
      (monomialEquiv_word ζ w).symm⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨ordered x, by rw [charge_content,content_ordered]; exact (neutral_iff x).mp h,
      by rw [monomialEquiv_word,content_ordered]⟩

end CatLib.Frobenius.TotalDegree
