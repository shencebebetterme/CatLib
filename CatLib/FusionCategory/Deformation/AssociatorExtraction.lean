/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:49:51 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorCoordinates
public import CatLib.FusionCategory.Deformation.AssociatorNormalization

/-! # Extracting all entries of the associator and its inverse

Starting with an actual graded presentation of a split fusion category,
read the matrices of `α` and `α⁻¹` between the two bases of fusion trees.
Naturality determines the image of arbitrary pure tensors. Projecting the
categorical pentagon onto each fourfold fusion tree yields the polynomial
equations for all multiplicities.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Presentation
open CategoryTheory FusionChannels

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M} {C : Type*} [Category.{0} C] [FusionCategory k C] (P : N.Presentation k C)
local notation "L" => GradedVec.line k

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

omit [Fintype I] in
private theorem line_map {a : I} {X : GradedVec k I} (x : Fiber X a) :
    component ((homFromLine a X).symm x) a (lineOne a) = x :=
  (homFromLine a X).apply_symm_apply x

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
  simp only [leftPath,rightPath,map_sum,map_smul,tensorHom_pure,line_map] at eq
  exact eq

/-- After adjusting the unit channels, reassociating `((a 𝟙) b)` leaves
every multiplicity index `i` fixed. -/
theorem normalized_triangle (a b d : I) (i : M) (hi : N.allows a b d i) (q : Path I M) :
    P.normalized.forwardCoeff a N.unit b d (a,N.unitSlot,i) q =
      if q = (b,N.unitSlot,i) then 1 else 0 := by
  let l := (N.mapTensorIso (Iso.refl (L a)) (P.normalized.leftUnitor (L b)))
  have h := congrArg (fun f => component f d (N.leftPath a N.unit b d (a,N.unitSlot,i)))
    (P.normalized.triangle (L a) (L b))
  have e : component l.hom d
      (component (P.normalized.associator (L a) (L N.unit) (L b)).hom d
        (N.leftPath a N.unit b d (a,N.unitSlot,i))) =
      component l.hom d (N.rightPath a N.unit b d (b,N.unitSlot,i)) := by
    rw [component_comp] at h
    refine h.trans ?_
    simp only [l,mapTensorIso,leftPath,rightPath,tensorHom_pure,component_id,Iso.refl_hom,
      P.normalized_left,P.normalized_right]
  have inv (x) : component l.inv d (component l.hom d x) = x := by
    rw [← component_comp,l.hom_inv_id,component_id]
  have he := congrArg (component l.inv d) e
  rw [inv,inv] at he
  rw [forwardCoeff,he,readRight_path]
  simp [rightValid,unit_left,hi,eq_comm]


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

/-- Evaluate the pentagon of the transported associator on a fourfold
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
      (P.pentagon (L a) (L b) (L c) (L d))
    simp only [leftPath,component_comp,tensorHom_pure,component_id,P.forward_on_pure,
      map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,four_coord hz ht he,
      smul_eq_mul] at eq
    simp [Path,Fintype.sum_prod_type,mul_ite,ite_and] at eq
    simpa only [Path,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc] using eq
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

/-- The full pair of normalized recoupling matrices extracted from `P`. -/
def recoupling : N.Recoupling k where
  F := P.normalized.forwardCoeff
  G := P.normalized.reverseCoeff
  supportF := P.normalized.forward_support
  supportG := P.normalized.reverse_support
  rows := P.normalized.coeff_rows
  columns := P.normalized.coeff_columns
  triangle := P.normalized_triangle
  pentagon := P.normalized.coeff_pentagon

/-- The extracted matrix agrees with the transported associator on all
graded spaces, including objects with nontrivial multiplicities. -/
theorem recoupling_assocHom (X Y Z : GradedVec k I) :
    assocHom P.recoupling X Y Z = (P.normalized.associator X Y Z).hom := by
  apply N.leftTriple_hom_ext
  intros
  rw [assocHom_pure,P.normalized.forward_on_pure]
  rfl

end CatLib.FusionMultiplicity.Rules.Presentation
