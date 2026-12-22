/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:11:33 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Support
public import CatLib.OperatorAlgebra.Subfactor.Frame

/-! # Self-adjoint Gram matrices for projective modules over a C⋆-algebra -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat

namespace Frame
variable {N : Type} [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  {X : ModuleCat.{0} N} (D : Frame X)

abbrev Block (n : ℕ) (N : Type) := CStarMatrix (Fin n) (Fin n) N

def gram : Block D.size N :=
  CStarMatrix.ofMatrix (Matrix.of fun i j => (D.q i ≫ D.p j).hom 1)

def mul (a : N) : regular N ⟶ regular N := elementEquiv (regular N) a

omit [PartialOrder N] [StarOrderedRing N] in
theorem mul_gram (i j : Fin D.size) : mul (D.gram i j) = D.q i ≫ D.p j :=
  (elementEquiv (regular N)).apply_symm_apply (D.q i ≫ D.p j)

omit [PartialOrder N] [StarOrderedRing N] in
theorem mul_comp (a b : N) : mul (a*b) = mul a ≫ mul b :=
  ModuleCat.hom_ext (LinearMap.ext fun t : N => (mul_assoc t a b).symm)

omit [PartialOrder N] [StarOrderedRing N] in
theorem mul_product (U V : Block D.size N) (i j : Fin D.size) :
    mul ((U * V) i j) = ∑ l, mul (U i l) ≫ mul (V l j) := by
  rw [CStarMatrix.mul_apply]
  simp_rw [← mul_comp]
  exact map_sum (elementEquiv (regular N)) _ _

omit [PartialOrder N] [StarOrderedRing N] in
theorem idempotent : D.gram * D.gram = D.gram := by
  ext i j
  apply (elementEquiv (regular N)).injective
  change mul ((D.gram * D.gram) i j) = mul (D.gram i j)
  rw [D.mul_product,D.mul_gram]
  simp_rw [D.mul_gram,Category.assoc,← Preadditive.comp_sum,
    ← Category.assoc (D.p _) (D.q _) (D.p j),← Preadditive.sum_comp,D.total,Category.id_comp]

include D in
/-- A frame on a finite projective left module can always be made
orthogonal, with the same size and the same analysis map. -/
theorem orthogonalize : ∃ E : Frame X, E.Orthogonal := by
  obtain ⟨Q,starQ,pq,qp⟩ := row_projection D.gram D.idempotent
  let q (i) := ∑ j, mul (Q i j) ≫ D.q j
  have gram' (i j : Fin D.size) : q i ≫ D.p j = mul (Q i j) := by
    have e := D.mul_product Q D.gram i j
    rw [qp] at e
    simp_rw [D.mul_gram] at e
    simp only [q,Preadditive.sum_comp,Category.assoc,e]
  have h (i : Fin D.size) : D.q i ≫ ∑ j, D.p j ≫ q j = D.q i := by
    suffices ∀ j, D.q i ≫ (∑ t, D.p t ≫ q t) ≫ D.p j = D.q i ≫ D.p j by
      have z (j) : (D.q i ≫ ∑ t, D.p t ≫ q t) ≫ D.p j ≫ D.q j =
          D.q i ≫ D.p j ≫ D.q j := by rw [← Category.assoc,Category.assoc (D.q i),this,Category.assoc]
      simpa only [← Preadditive.comp_sum,D.total,Category.comp_id] using
        Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => z j)
    intro j
    have e := D.mul_product D.gram Q i j
    rw [pq] at e
    simp_rw [D.mul_gram] at e
    simp only [Preadditive.sum_comp,Preadditive.comp_sum,Category.assoc,gram']
    simpa only [Category.assoc] using e.symm
  have total : ∑ j, D.p j ≫ q j = 𝟙 X := by
    have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => congrArg (D.p i ≫ ·) (h i))
    simpa only [← Category.assoc,← Preadditive.sum_comp,D.total,Category.id_comp] using e
  refine ⟨⟨D.size,D.p,q,total⟩,?_⟩
  intro i j
  change star ((q i ≫ D.p j).hom 1) = (q j ≫ D.p i).hom 1
  rw [gram',gram']
  change star (1 * Q i j) = 1 * Q j i
  rw [one_mul,one_mul,← CStarMatrix.star_apply,starQ]

end Frame

end CatLib.Subfactor
