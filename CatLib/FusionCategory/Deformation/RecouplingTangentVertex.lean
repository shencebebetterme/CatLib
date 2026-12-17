/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:57:02 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorCoordinates
public import CatLib.FusionCategory.Deformation.RecouplingTangentCocycle

/-! # Reading a natural tensor variation in trivalent vertex coordinates

The maps `L a ⟶ X` turn the generator of a homogeneous line into arbitrary
vectors in the fiber `X a`. Thus the slot matrix obtained from a natural
two-cochain on pairs of lines acts by the same matrix on every pure tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory FusionChannels CatLib.Affine CatLib.DavydovYetter
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    (N : Rules I M)
local notation "L" => GradedVec.line k

/-- The pure generator for one multiplicity slot. -/
def pairVector (a b c : I) (i : M) : Fiber (N.tensor (L a) (L b)) c :=
  N.pure _ _ a b c i (lineOne a) (lineOne b)

/-- The dual coordinate, extended by zero on absent slots. -/
def readPair (a b c : I) (i : M) : Fiber (N.tensor (L a) (L b)) c →ₗ[k] k :=
  N.slotCoord a b c i (lineCoord a) (lineCoord b)

@[simp] theorem readPair_vector (a b c : I) (i j : M) :
    N.readPair a b c j (N.pairVector (k := k) a b c i) =
      if i = j ∧ N.allows a b c i then 1 else 0 := by
  by_cases h : i = j <;> simp [readPair, pairVector, slotCoord_pure, h]

theorem readPair_zero {a b c : I} {i : M} (h : ¬N.allows a b c i) :
    N.readPair (k := k) a b c i = 0 := by
  apply N.pair_ext
  intro j hj
  change N.readPair a b c i (N.pairVector (k := k) a b c j) = 0
  have ne : j ≠ i := by rintro rfl; contradiction
  simp [ne]

/-- Resolution of the identity for a pair of homogeneous lines. -/
theorem expandPair (a b c : I) (v : Fiber (N.tensor (L a) (L b)) c) :
    v = ∑ i, N.readPair a b c i v • N.pairVector a b c i := by
  have h : LinearMap.id = ∑ i, (N.readPair (k := k) a b c i).smulRight (N.pairVector a b c i) := by
    apply N.pair_ext
    intro i hi
    change LinearMap.id (N.pairVector (k := k) a b c i) = _
    change _ = (∑ j, (N.readPair (k := k) a b c j).smulRight (N.pairVector a b c j))
      (N.pairVector a b c i)
    simp [LinearMap.sum_apply, hi, ite_smul]
  simpa only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smulRight_apply] using
    DFunLike.congr_fun h v

namespace Recoupling
variable {N} (A : N.Recoupling k) (u : TwoCochain (𝟭 A.Space))

/-- A component of a categorical two-cochain, in the underlying graded category. -/
abbrev comparison (X Y : GradedVec k I) : N.tensor X Y ⟶ N.tensor X Y := u.atTensor X Y

/-- The matrix of a two-cochain, with rows indexed by source slots. -/
def vertexEntry (a b c : I) (i j : M) : k :=
  N.readPair a b c j (component (A.comparison u (L a) (L b)) c (N.pairVector a b c i))

theorem vertexEntry_invalid_row {a b c : I} {i : M} (j : M) (hi : ¬N.allows a b c i) :
    A.vertexEntry u a b c i j = 0 := by
  simp [vertexEntry, pairVector, pure, hi]

theorem vertexEntry_invalid_col {a b c : I} (i : M) {j : M} (hj : ¬N.allows a b c j) :
    A.vertexEntry u a b c i j = 0 := by
  simp [vertexEntry, N.readPair_zero hj]

/-- Naturality propagates a change of basis on the homogeneous lines to all pure tensors. -/
theorem comparison_pure (X Y : GradedVec k I) (a b c : I) (i : M)
    (x : Fiber X a) (y : Fiber Y b) :
    component (A.comparison u X Y) c (N.pure X Y a b c i x y) =
    ∑ j, A.vertexEntry u a b c i j • N.pure X Y a b c j x y := by
  let f := (homFromLine a X).symm x
  let g := (homFromLine b Y).symm y
  have hf : component f a (lineOne a) = x := (homFromLine a X).apply_symm_apply _
  have hg : component g b (lineOne b) = y := (homFromLine b Y).apply_symm_apply _
  have e : N.tensorHom f g ≫ A.comparison u X Y =
      A.comparison u (L a) (L b) ≫ N.tensorHom f g := u.natural f g
  have he := congrArg (fun p => component p c (N.pairVector a b c i)) e
  rw [component_comp, component_comp, N.expandPair a b c (component _ _ _)] at he
  simpa only [vertexEntry, pairVector, tensorHom_pure, hf, hg, map_sum, _root_.map_smul] using he

/-- On the identity two-cochain, the active slots carry identity matrices. -/
def identityPair : TwoCochain (𝟭 A.Space) := (Functor.curriedTensorPreIsoPost (𝟭 A.Space)).hom

theorem vertexEntry_identity (a b c : I) (i j : M) :
    A.vertexEntry A.identityPair a b c i j = if i = j ∧ N.allows a b c i then 1 else 0 := by
  change N.readPair a b c j (component (𝟙 _) c (N.pairVector (k := k) a b c i)) = _
  rw [component_id, readPair_vector]

theorem vertexEntry_shift (r : k) (a b c : I) (i j : M) :
    A.vertexEntry (u - r • A.identityPair) a b c i j =
      A.vertexEntry u a b c i j - r * A.vertexEntry A.identityPair a b c i j := by
  change N.readPair a b c j
    (component (A.comparison u (L a) (L b) - r • A.comparison A.identityPair (L a) (L b)) c
      (N.pairVector a b c i)) = _
  rw [sub_eq_add_neg, ← neg_smul]
  simp only [vertexEntry, component_add_apply, component_smul_apply, map_add, _root_.map_smul,
    smul_eq_mul, neg_mul, sub_eq_add_neg]

theorem d₂_identityPair : d₂ (𝟭 A.Space) k A.identityPair = 0 := by
  ext X Y Z
  change AssociatorCochain.atTriple (d₂ (𝟭 A.Space) k A.identityPair) X Y Z = 0
  rw [d₂_identity]
  have hi (P Q : A.Space) : A.identityPair.atTensor P Q = 𝟙 (P ⊗ Q) := rfl
  simp [hi]


/-- The infinitesimal tensorator on the two left vertices. -/
def leftChange (X Y Z : GradedVec k I) :
    N.tensor (N.tensor X Y) Z ⟶ N.tensor (N.tensor X Y) Z :=
  N.tensorHom (A.comparison u X Y) (𝟙 Z) + A.comparison u (N.tensor X Y) Z

/-- The infinitesimal tensorator on the two right vertices. -/
def rightChange (X Y Z : GradedVec k I) :
    N.tensor X (N.tensor Y Z) ⟶ N.tensor X (N.tensor Y Z) :=
  N.tensorHom (𝟙 X) (A.comparison u Y Z) + A.comparison u X (N.tensor Y Z)

theorem leftChange_path (a b c d x : I) (i j : M) :
    component (A.leftChange u (L a) (L b) (L c)) d (N.leftPath a b c d (x,i,j)) =
      (∑ r, A.vertexEntry u a b x i r • N.leftPath a b c d (x,r,j)) +
      ∑ r, A.vertexEntry u x c d j r • N.leftPath a b c d (x,i,r) := by
  simp only [leftChange, leftPath, component_add_apply, tensorHom_pure, component_id,
    comparison_pure, map_sum, _root_.map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

theorem rightChange_path (a b c d y : I) (l m : M) :
    component (A.rightChange u (L a) (L b) (L c)) d (N.rightPath a b c d (y,l,m)) =
      (∑ r, A.vertexEntry u b c y l r • N.rightPath a b c d (y,r,m)) +
      ∑ r, A.vertexEntry u a y d m r • N.rightPath a b c d (y,l,r) := by
  simp only [rightChange, rightPath, component_add_apply, tensorHom_pure, component_id,
    comparison_pure, map_sum, _root_.map_smul]

variable (D : N.Recoupling (DualNumber k))

/-- A primitive of the tangent cocycle gives the linearized comparison square. -/
theorem change_assoc (h : -(d₂ (𝟭 A.Space) k u) = A.tangentCochain D)
    (X Y Z : GradedVec k I) :
    A.leftChange u X Y Z ≫ assocHom A X Y Z =
      D.tangentHom X Y Z + assocHom A X Y Z ≫ A.rightChange u X Y Z := by
  have he := congrArg (fun t : AssociatorCochain A.Space => t.atTriple X Y Z) h
  change -AssociatorCochain.atTriple (d₂ (𝟭 A.Space) k u) X Y Z = _ at he
  rw [d₂_identity, neg_sub, sub_eq_iff_eq_add] at he
  exact he

theorem read_assoc (a b c d : I) (p q : Path I M) :
    N.readRight a b c d q (component (assocHom A (L a) (L b) (L c)) d (N.leftPath a b c d p)) =
      A.F a b c d p q := by
  have hh : component (assocHom A (L a) (L b) (L c)) d (N.leftPath a b c d p) =
      ∑ r, A.F a b c d p r • N.rightPath a b c d r :=
    assocHom_pure A _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hh, map_sum, Finset.sum_eq_single q]
  · by_cases hq : N.rightValid a b c d q
    · simp [hq]
    · have he : A.F a b c d p q = 0 := Classical.byContradiction fun hn => hq (A.supportF _ _ _ _ _ _ hn).2
      simp [he]
  · intro r _ hr
    simp [hr]
  · simp

theorem read_tangent (a b c d : I) (p q : Path I M) :
    N.readRight a b c d q
        (component (D.tangentHom (L a) (L b) (L c)) d (N.leftPath a b c d p)) =
      (D.F a b c d p q).snd := by
  have hh : component (D.tangentHom (L a) (L b) (L c)) d (N.leftPath a b c d p) =
      ∑ r, (D.F a b c d p r).snd • N.rightPath a b c d r :=
    tangentHom_pure D _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hh, map_sum, Finset.sum_eq_single q]
  · by_cases hq : N.rightValid a b c d q
    · simp [hq]
    · have he : D.F a b c d p q = 0 := Classical.byContradiction fun hn => hq (D.supportF _ _ _ _ _ _ hn).2
      simp [he]
  · intro r _ hr
    simp [hr]
  · simp


theorem read_change_path (a b c d y : I) (l m : M) (hq : N.rightValid a b c d (y,l,m))
    (z : I) (i j : M) :
    N.readRight a b c d (y,l,m)
        (component (A.rightChange u (L a) (L b) (L c)) d (N.rightPath a b c d (z,i,j))) =
      (if z = y ∧ j = m then A.vertexEntry u b c y i l else 0) +
      (if z = y ∧ i = l then A.vertexEntry u a y d j m else 0) := by
  have e (r : Path I M) :
      N.readRight a b c d (y,l,m) (N.rightPath (k := k) a b c d r) =
        if r = (y,l,m) then 1 else 0 := by
    by_cases h : r = (y,l,m) <;> simp [h, hq]
  rw [rightChange_path, map_add, map_sum, map_sum]
  simp only [_root_.map_smul, e, smul_eq_mul, mul_ite, mul_one, mul_zero, Prod.mk.injEq]
  by_cases hz : z = y
  · subst z
    by_cases hj : j = m <;> by_cases hi : i = l <;> simp [hj, hi]
  · simp [hz]

theorem read_assoc_change (a b c d y : I) (l m : M) (hq : N.rightValid a b c d (y,l,m))
    (p : Path I M) :
    N.readRight a b c d (y,l,m) (component (assocHom A (L a) (L b) (L c) ≫
        A.rightChange u (L a) (L b) (L c)) d (N.leftPath a b c d p)) =
      (∑ r, A.F a b c d p (y,r,m) * A.vertexEntry u b c y r l) +
      ∑ r, A.F a b c d p (y,l,r) * A.vertexEntry u a y d r m := by
  have hh : component (assocHom A (L a) (L b) (L c)) d (N.leftPath a b c d p) =
      ∑ r, A.F a b c d p r • N.rightPath a b c d r :=
    assocHom_pure A _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [component_comp, hh]
  simp only [Path, Fintype.sum_prod_type, map_sum, _root_.map_smul, A.read_change_path u _ _ _ _ _ _ _ hq,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, ite_and, mul_ite, mul_zero]
  simp [Finset.sum_ite_irrel]

/-- The differential in individual matrix entries. Rows are left paths and
columns are right paths, with both multiplicity indices retained. -/
theorem linearized_entry_valid (h : -(d₂ (𝟭 A.Space) k u) = A.tangentCochain D)
    (a b c d x y : I) (i j l m : M) (hq : N.rightValid a b c d (y,l,m)) :
    (∑ r, A.vertexEntry u a b x i r * A.F a b c d (x,r,j) (y,l,m)) +
      (∑ r, A.vertexEntry u x c d j r * A.F a b c d (x,i,r) (y,l,m)) =
    (D.F a b c d (x,i,j) (y,l,m)).snd +
      ((∑ r, A.F a b c d (x,i,j) (y,r,m) * A.vertexEntry u b c y r l) +
       (∑ r, A.F a b c d (x,i,j) (y,l,r) * A.vertexEntry u a y d r m)) := by
  have he := congrArg (fun f => N.readRight a b c d (y,l,m)
    (component f d (N.leftPath a b c d (x,i,j)))) (A.change_assoc u D h (L a) (L b) (L c))
  rw [component_add_apply, map_add, read_tangent, read_assoc_change _ _ _ _ _ _ _ _ _ hq,
    component_comp, leftChange_path] at he
  simpa only [map_add, map_sum, _root_.map_smul, read_assoc, smul_eq_mul] using he

end Recoupling
end CatLib.FusionMultiplicity.Rules
