/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:32:50 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Associator
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-! # Admissible path matrices of a recoupling

Following the F-matrix convention of TauCeti's monoidal F-symbols, rows are left paths
and columns are right paths. CatLib stores the inverse coefficient with the same argument
order as the forward coefficient, so its arguments are exchanged in the inverse matrix.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity.Rules

universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Field k] (N : Rules I M)

/-- Admissible basis paths through the left-associated triple tensor product. -/
abbrev LeftPath (a b c d : I) := {p : Path I M // N.leftValid a b c d p}

/-- Admissible basis paths through the right-associated triple tensor product. -/
abbrev RightPath (a b c d : I) := {p : Path I M // N.rightValid a b c d p}

namespace Recoupling
variable {N} (A : N.Recoupling k)

/-- Forward change of fusion basis restricted to admissible paths. -/
def fMatrix (a b c d : I) : Matrix (N.LeftPath a b c d) (N.RightPath a b c d) k :=
  fun p q => A.F a b c d p q

/-- Inverse change of basis with right paths indexing the rows. -/
def invFMatrix (a b c d : I) : Matrix (N.RightPath a b c d) (N.LeftPath a b c d) k :=
  fun q p => A.G a b c d p q

private theorem sum_supported {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → k) (h : ∀ i, ¬ p i → f i = 0) :
    ∑ i : Subtype p, f i = ∑ i, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  rw [Finset.sum_eq_zero (fun (i : {x // ¬ p x}) _ => h i i.property), add_zero]

@[simp] theorem fMatrix_mul_invFMatrix (a b c d : I) :
    A.fMatrix a b c d * A.invFMatrix a b c d = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ r : N.RightPath a b c d, A.F a b c d p r * A.G a b c d q r) = _
  rw [sum_supported (fun r => N.rightValid a b c d r = true)
    (fun r => A.F a b c d p r * A.G a b c d q r), A.rows]
  · simp [p.property, Subtype.ext_iff]
  · intro r hr
    have : A.F a b c d p r = 0 := by
      by_contra hn
      exact hr (A.supportF _ _ _ _ _ _ hn).2
    simp [this]

@[simp] theorem invFMatrix_mul_fMatrix (a b c d : I) :
    A.invFMatrix a b c d * A.fMatrix a b c d = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ r : N.LeftPath a b c d, A.G a b c d r p * A.F a b c d r q) = _
  rw [sum_supported (fun r => N.leftValid a b c d r = true)
    (fun r => A.G a b c d r p * A.F a b c d r q), A.columns]
  · simp [p.property, Subtype.ext_iff]
  · intro r hr
    have : A.G a b c d r p = 0 := by
      by_contra hn
      exact hr (A.supportG _ _ _ _ _ _ hn).1
    simp [this]

/-- Associativity preserves the number of admissible fusion paths, counting multiplicities. -/
theorem card_leftPath_eq_card_rightPath (A : N.Recoupling k) (a b c d : I) :
    Fintype.card (N.LeftPath a b c d) = Fintype.card (N.RightPath a b c d) :=
  Matrix.square_of_invertible _ _ (A.fMatrix_mul_invFMatrix a b c d) (A.invFMatrix_mul_fMatrix a b c d)

/-- For fixed fusion rules, the admissible forward matrices determine the entire recoupling. -/
@[ext] theorem ext {A B : N.Recoupling k} (hf : ∀ a b c d, A.fMatrix a b c d = B.fMatrix a b c d) :
    A = B := by
  have hg (a b c d : I) : A.invFMatrix a b c d = B.invFMatrix a b c d := by
    calc
      _ = A.invFMatrix a b c d * (B.fMatrix a b c d * B.invFMatrix a b c d) := by simp
      _ = _ := by rw [← hf, ← Matrix.mul_assoc, invFMatrix_mul_fMatrix, Matrix.one_mul]
  have coeff {F G : I → I → I → I → Path I M → Path I M → k}
      (hF : ∀ a b c d p q, F a b c d p q ≠ 0 → N.leftValid a b c d p ∧ N.rightValid a b c d q)
      (hG : ∀ a b c d p q, G a b c d p q ≠ 0 → N.leftValid a b c d p ∧ N.rightValid a b c d q)
      (eq : ∀ a b c d (p : N.LeftPath a b c d) (q : N.RightPath a b c d),
        F a b c d p q = G a b c d p q) : F = G := by
    funext a b c d p q
    by_cases h : N.leftValid a b c d p ∧ N.rightValid a b c d q
    · exact eq a b c d ⟨p,h.1⟩ ⟨q,h.2⟩
    · simp [(not_imp_comm.mp (hF a b c d p q)) h, (not_imp_comm.mp (hG a b c d p q)) h]
  have f := coeff A.supportF B.supportF (fun a b c d p q => congrFun (congrFun (hf a b c d) p) q)
  have g := coeff A.supportG B.supportG (fun a b c d p q => congrFun (congrFun (hg a b c d) q) p)
  cases A
  cases B
  cases f
  cases g
  rfl

end Recoupling
end CatLib.FusionMultiplicity.Rules
