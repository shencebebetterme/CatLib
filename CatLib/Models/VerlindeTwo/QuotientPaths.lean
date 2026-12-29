/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:17:58 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.QuotientChannels
public import CatLib.Models.VerlindeTwo.Reassociate
public import CatLib.Models.VerlindeTwo.DividedPaths

/-! # The associator in the two fusion-tree bases

We pass the actual three-factor reassociation isomorphism and the four
channel morphisms to the trace quotient. The composite between alcove
outputs vanishes for distinct outputs. For equal outputs it is the
corresponding F-entry times the identity, in the chosen channel bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Matrix CatLib.QuantumSL2
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c d e u v : Weight)

/-- Include a left channel while leaving the final tensor factor untouched. -/
def rawAppendInc : pair hq u c ⟶ leftTriple hq a b c :=
  ⟨_,(inc_divided hq a b u).product (DividedIntertwines.id (dividedAction hq c)) (parameter hq)⟩

/-- Project a right channel while leaving the initial tensor factor untouched. -/
def rawPrependProj : rightTriple hq a b c ⟶ pair hq a v :=
  ⟨_,(DividedIntertwines.id (dividedAction hq a)).product (proj_divided hq b c v) (parameter hq)⟩

def rawPath : alcove hq d ⟶ alcove hq e :=
  ⟨pathMatrix q a b c d e u v,path_divided hq a b c d e u v⟩

/-- The two fusion paths with the intervening associator give exactly the
matrix of the quantum-module overlap. -/
theorem raw_associator_path :
    ((rawInc hq u c d ≫ rawAppendInc hq a b c u) ≫ (tripleIso hq a b c).hom) ≫
      (rawPrependProj hq a b c v ≫ rawProj hq a v e) = rawPath hq a b c d e u v := by
  apply Subtype.ext
  let L := (inc q a b u ⊗ₖ (1 : Matrix (BasisIndex c) (BasisIndex c) k)) * inc q u c d
  let R := proj q a v e * ((1 : Matrix (BasisIndex a) (BasisIndex a) k) ⊗ₖ proj q b c v)
  let s := (Equiv.prodAssoc (BasisIndex a) (BasisIndex b) (BasisIndex c)).symm
  change R * ((1 : Matrix ((BasisIndex a × BasisIndex b) × BasisIndex c)
    ((BasisIndex a × BasisIndex b) × BasisIndex c) k).submatrix s id * L)
    = R * L.submatrix s id
  conv_rhs => rw [← Matrix.one_mul L,submatrix_mul _ _ s id id Function.bijective_id,
    submatrix_id_id]

def appendInc : (project hq).obj (pair hq u c) ⟶ (project hq).obj (leftTriple hq a b c) :=
  (project hq).map (rawAppendInc hq a b c u)

def prependProj : (project hq).obj (rightTriple hq a b c) ⟶ (project hq).obj (pair hq a v) :=
  (project hq).map (rawPrependProj hq a b c v)

/-- Passage to the quotient respects the two paths and their rebracketing. -/
theorem projected_associator_path :
    channelInc hq u c d ≫ appendInc hq a b c u ≫ (projectedAssoc hq a b c).hom ≫
      prependProj hq a b c v ≫ channelProj hq a v e =
        (project hq).map (rawPath hq a b c d e u v) := by
  rw [← raw_associator_path]
  simp only [channelInc,appendInc,projectedAssoc,Functor.mapIso_hom,prependProj,
    channelProj,Functor.map_comp,Category.assoc]

theorem projected_different_outputs (h : e ≠ d) :
    channelInc hq u c d ≫ appendInc hq a b c u ≫ (projectedAssoc hq a b c).hom ≫
      prependProj hq a b c v ≫ channelProj hq a v e = 0 := by
  rw [projected_associator_path,← (project hq).map_zero]
  exact congrArg _ (Subtype.ext (different_outputs hq a b c d u v e h))

/-- The F-entries are the coefficients of the projected associator in the
two bases of fusion paths. -/
theorem recoupling_in_quotient (h₁ : channel a b u) (h₂ : channel u c d)
    (h₃ : channel b c v) (h₄ : channel a v d) :
    channelInc hq u c d ≫ appendInc hq a b c u ≫ (projectedAssoc hq a b c).hom ≫
      prependProj hq a b c v ≫ channelProj hq a v d =
        (quantumRecoupling hq).F (label a) (label b) (label c) (label d)
          (label u,(),()) (label v,(),()) • 𝟙 _ := by
  rw [projected_associator_path,← (project hq).map_id,← (project hq).map_smul]
  exact congrArg _ (Subtype.ext (recoupling_on_modules hq a b c d u v h₁ h₂ h₃ h₄))

end CatLib.VerlindeTwo.Summand
