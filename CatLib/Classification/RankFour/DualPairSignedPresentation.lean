/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:58:34 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Sphericalization.SignedSymmetries

public import CatLib.Classification.RankFour.DualPairSignedRing
public import CatLib.Classification.RankFour.DualPairCharacters
public import CatLib.Classification.RankFour.NormalForm

/-! # The signed dual-pair presentation is the actual quotient of the cover

The positive lifts preserve the unit and commute with duals. Consequently
twice their multiplicity minus the ambient multiplicity has the same
unit, pairing and cyclic symmetries. Positivity of the dimension at the
self-dual nonunit equates the two possible oriented coefficients.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter
open scoped Classical
namespace CatLib.RankFour.DualPairCover
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

export CatLib.BalancedCover (positiveClass)

variable (C)
open scoped CatLib.RankFour.DualPairCover.Cover

private def provisional (a b c d e f q : ℤ) : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]],
    ![![0,1,0,0], ![1,a,b,b], ![0,b,c,d], ![0,b,d,q]],
    ![![0,0,1,0], ![0,b,q,d], ![0,d,e,f], ![1,c,e,e]],
    ![![0,0,0,1], ![0,b,d,c], ![1,q,e,e], ![0,d,f,e]]]

/-- The signed table of the normalized cover has the same six-parameter
presentation as the unsigned table, and satisfies the four signed equations. -/
theorem signed_normal_form (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i)) :
    ∃ a b c d e f : ℤ, (fun i j l => signedCoefficient C (x i) (x j) (x l)) =
      dualPairTable a b c d e f ∧ DualPairEquations a b c d e f := by
  let t (i j l : Fin 4) := signedCoefficient C (x i) (x j) (x l)
  have rules : BalancedCover.Symmetries 0 pairDual t := BalancedCover.signed_symmetries C x u dual
  obtain ⟨unitL,unitR,pairing,anti,cycle⟩ := rules
  have twice (i j k) : t i j k = t (pairDual k) i (pairDual j) := by
    have di (i) : pairDual (pairDual i) = i := by fin_cases i <;> rfl
    simpa only [di] using (cycle i j k).trans (cycle _ _ _)
  let a := t 1 1 1
  let b := t 1 1 2
  let c := t 1 2 2
  let d := t 1 2 3
  let e := t 2 2 2
  let f := t 2 2 3
  let q := t 1 3 3
  have shape : t = provisional a b c d e f q := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [provisional, Matrix.cons_val, unitL, unitR, pairing, pairDual,
        a, b, c, d, e, f, q] <;>
      first | exact cycle _ _ _ | exact twice _ _ _ | exact anti _ _ _
            | exact (cycle _ _ _).trans (anti _ _ _) | exact (twice _ _ _).trans (anti _ _ _)

  let v (i : Fin 4) := quantumDimension ℂ (comparison.hom.app (x i).rep)
  have ch (i j) : v i * v j = ∑ k, (t i j k : ℂ)*v k := by
    have eq := dimension_product C (x i) (x j)
    rw [← x.sum_comp] at eq
    simpa [t,v,signedCoefficient,lift] using eq
  have cq : c = q := by
    have m := (ch 2 3).symm.trans ((mul_comm _ _).trans (ch 3 2))
    rw [shape] at m
    norm_num [provisional,Fin.sum_univ_four,Matrix.cons_val] at m
    have nz : v 1 ≠ 0 := simple_quantumDimension_ne_zero (X := (x 1).rep) ℂ (comparison.app (x 1).rep)
    exact m.resolve_right nz
  have val : t = dualPairTable a b c d e f := by
    rw [shape,←cq]
    rfl
  refine ⟨a,b,c,d,e,f,val,(dualPair_associative_iff ..).mp ?_⟩
  rw [← val]
  intro i j k l
  have h := signedCoefficient_assoc C (x i) (x j) (x k) (x l)
  rw [← x.sum_comp, ← x.sum_comp] at h
  exact h

end CatLib.RankFour.DualPairCover
