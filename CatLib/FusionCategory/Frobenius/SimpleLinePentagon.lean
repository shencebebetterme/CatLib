/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:50:33 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorCoordinates

/-! # Extracting a pentagon from natural isomorphisms on the graded tensor product

The coefficient computations below adapt Ce Shen's
`Deformation/AssociatorExtraction.lean` (Copyright (c) 2026 Ce Shen).
Here one only needs the pentagon on four homogeneous lines. No tensor
equivalence with an already known category is part of the data. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open CategoryTheory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
  {N : Rules I M}
local notation "L" => GradedVec.line k

structure Candidate (N : Rules I M) (k : Type) [Field k] where
  associator (X Y Z : GradedVec k I) : N.tensor (N.tensor X Y) Z ≅ N.tensor X (N.tensor Y Z)
  associator_naturality {X X' Y Y' Z Z' : GradedVec k I}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    N.tensorHom (N.tensorHom f g) h ≫ (associator X' Y' Z').hom =
      (associator X Y Z).hom ≫ N.tensorHom f (N.tensorHom g h)
  pentagon (a b c d : I) :
    N.tensorHom (associator (GradedVec.line k a) (GradedVec.line k b)
      (GradedVec.line k c)).hom (𝟙 (GradedVec.line k d)) ≫
      (associator (GradedVec.line k a) (N.tensor (GradedVec.line k b) (GradedVec.line k c))
        (GradedVec.line k d)).hom ≫
      N.tensorHom (𝟙 (GradedVec.line k a))
        (associator (GradedVec.line k b) (GradedVec.line k c) (GradedVec.line k d)).hom =
    (associator (N.tensor (GradedVec.line k a) (GradedVec.line k b))
      (GradedVec.line k c) (GradedVec.line k d)).hom ≫
      (associator (GradedVec.line k a) (GradedVec.line k b)
        (N.tensor (GradedVec.line k c) (GradedVec.line k d))).hom

namespace Candidate
variable (P : Candidate N k)

/-- Coefficient of `q` in `α(p)` for homogeneous lines of degrees `a,b,c`. -/
def forwardCoeff (a b c d : I) (p q : Path I M) : k :=
  N.readRight a b c d q
    (component (P.associator (L a) (L b) (L c)).hom d (N.leftPath a b c d p))

/-- Coefficient of `p` in `α⁻¹(q)` with the same convention for the two indices. -/
def reverseCoeff (a b c d : I) (p q : Path I M) : k :=
  N.readLeft a b c d p
    (component (P.associator (L a) (L b) (L c)).inv d (N.rightPath a b c d q))

theorem forward_support (a b c d : I) (p q : Path I M) (h : P.forwardCoeff a b c d p q ≠ 0) :
    N.leftValid a b c d p ∧ N.rightValid a b c d q := by
  constructor <;> by_contra e
  · simp [forwardCoeff,N.leftPath_zero e] at h
  · simp [forwardCoeff,N.readRight_zero e] at h

theorem reverse_support (a b c d : I) (p q : Path I M) (h : P.reverseCoeff a b c d p q ≠ 0) :
    N.leftValid a b c d p ∧ N.rightValid a b c d q := by
  constructor <;> by_contra e
  · simp [reverseCoeff,N.readLeft_zero e] at h
  · simp [reverseCoeff,N.rightPath_zero e] at h

theorem forward_on_lines (a b c d : I) (p : Path I M) :
    component (P.associator (L a) (L b) (L c)).hom d (N.leftPath a b c d p) =
      ∑ q, P.forwardCoeff a b c d p q • N.rightPath a b c d q := N.expandRight _ _ _ _ _

theorem reverse_on_lines (a b c d : I) (q : Path I M) :
    component (P.associator (L a) (L b) (L c)).inv d (N.rightPath a b c d q) =
      ∑ p, P.reverseCoeff a b c d p q • N.leftPath a b c d p := N.expandLeft _ _ _ _ _

theorem coeff_rows (a b c d : I) (p r : Path I M) :
    ∑ q, P.forwardCoeff a b c d p q * P.reverseCoeff a b c d r q =
      if p = r ∧ N.leftValid a b c d p then 1 else 0 := by
  have e := congrArg (fun f => N.readLeft a b c d r (component f d (N.leftPath a b c d p)))
    (P.associator (L a) (L b) (L c)).hom_inv_id
  simp only [component_comp,P.forward_on_lines,map_sum,map_smul,smul_eq_mul,component_id,
    readLeft_path] at e
  exact e

theorem coeff_columns (a b c d : I) (q r : Path I M) :
    ∑ p, P.reverseCoeff a b c d p q * P.forwardCoeff a b c d p r =
      if q = r ∧ N.rightValid a b c d q then 1 else 0 := by
  have e := congrArg (fun f => N.readRight a b c d r (component f d (N.rightPath a b c d q)))
    (P.associator (L a) (L b) (L c)).inv_hom_id
  simp only [component_comp,P.reverse_on_lines,map_sum,map_smul,smul_eq_mul,component_id,
    readRight_path] at e
  exact e

/-- Naturality along the three maps from homogeneous lines extends the
matrix expansion of `α` to arbitrary graded objects. -/
theorem forward_on_pure (X Y Z : GradedVec k I) (a b c d t : I) (i j : M)
    (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c) :
    component (P.associator X Y Z).hom d (N.pure _ Z t c d j (N.pure X Y a b t i x y) z) =
      ∑ q, P.forwardCoeff a b c d (t,i,j) q •
        N.pure X _ a q.1 d q.2.2 x (N.pure Y Z b c q.1 q.2.1 y z) := by
  have eq := congrArg (fun f => component f d (N.leftPath (k := k) a b c d (t,i,j)))
    (P.associator_naturality ((homFromLine a X).symm x) ((homFromLine b Y).symm y)
      ((homFromLine c Z).symm z))
  simp only [component_comp,P.forward_on_lines] at eq
  simp only [leftPath,rightPath,map_sum,map_smul,Rules.tensorHom_pure,line_map] at eq
  exact eq

private theorem four_coord {a b c d e z t : I} {l m n : M}
    (hz : N.allows c d z l) (ht : N.allows b z t m) (he : N.allows a t e n)
    (w r : I) (i j k' : M) :
    N.slotCoord a t e n (lineCoord (k := k) a) (N.readRight b c d t (z,l,m))
      (N.pure _ _ a r e k' (lineOne a)
        (N.pure _ _ b w r j (lineOne b) (N.pure _ _ c d w i (lineOne c) (lineOne d)))) =
      if w = z ∧ i = l ∧ j = m ∧ r = t ∧ k' = n then 1 else 0 := by
  by_cases hr : r = t
  · subst r
    rw [slotCoord_pure,lineCoord_one,one_mul]
    change (if _ then N.readRight _ _ _ _ _ (N.rightPath _ _ _ _ (w,i,j)) else _) = _
    rw [readRight_path]
    by_cases hw : w = z <;> by_cases hi : i = l <;> by_cases hj : j = m <;>
      simp [rightValid,hw,hi,hj,hz,ht,he]
  · rw [N.slotCoord_right_off hr]
    simp [hr]

/-- Evaluate the pentagon of the candidate associator on a fourfold
pure tensor, then take the coefficient of the fixed right-associated tree. -/
theorem coeff_pentagon (a b c d e x p z t : I) (i j k' l m n : M) :
    (∑ q : Path I M, ∑ v : M, P.forwardCoeff a b c p (x,i,j) q *
      P.forwardCoeff a q.1 d e (p,q.2.2,k') (t,v,n) *
      P.forwardCoeff b c d t (q.1,q.2.1,v) (z,l,m)) =
    ∑ g : M, P.forwardCoeff x c d e (p,j,k') (z,l,g) *
      P.forwardCoeff a b z e (x,i,g) (t,m,n) := by
  by_cases h : N.allows c d z l ∧ N.allows b z t m ∧ N.allows a t e n
  · obtain ⟨hz,ht,he⟩ := h
    have eq := congrArg (fun f =>
      N.slotCoord a t e n (lineCoord (k := k) a) (N.readRight b c d t (z,l,m))
        (component f e (N.pure _ _ p d e k' (N.leftPath a b c p (x,i,j)) (lineOne d))))
      (P.pentagon a b c d)
    simp only [leftPath,component_comp,Rules.tensorHom_pure,component_id,P.forward_on_pure,
      map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,four_coord hz ht he,
      smul_eq_mul] at eq
    simp [FusionMultiplicity.Path,Fintype.sum_prod_type,mul_ite,ite_and] at eq
    simpa only [FusionMultiplicity.Path,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc] using eq
  · trans 0
    · apply Finset.sum_eq_zero
      intro q _
      apply Finset.sum_eq_zero
      intro v _
      by_contra ne
      have r := (P.forward_support _ _ _ _ _ _ (right_ne_zero_of_mul ne)).2
      have s := (P.forward_support _ _ _ _ _ _ (right_ne_zero_of_mul
        (left_ne_zero_of_mul ne))).2
      simp only [rightValid,Bool.and_eq_true] at r s
      exact h ⟨r.1,r.2,s.2⟩
    · symm
      apply Finset.sum_eq_zero
      intro g _
      by_contra ne
      have r := (P.forward_support _ _ _ _ _ _ (left_ne_zero_of_mul ne)).2
      have s := (P.forward_support _ _ _ _ _ _ (right_ne_zero_of_mul ne)).2
      simp only [rightValid,Bool.and_eq_true] at r s
      exact h ⟨r.1,s⟩

def extract (triangle : ∀ (a b d : I) (i : M), N.allows a b d i → ∀ q,
    P.forwardCoeff a N.unit b d (a,N.unitSlot,i) q =
      if q = (b,N.unitSlot,i) then 1 else 0) : N.Recoupling k where
  F := P.forwardCoeff
  G := P.reverseCoeff
  supportF := P.forward_support
  supportG := P.reverse_support
  rows := P.coeff_rows
  columns := P.coeff_columns
  triangle := triangle
  pentagon := P.coeff_pentagon

end Candidate


end CatLib.Frobenius.Growth
