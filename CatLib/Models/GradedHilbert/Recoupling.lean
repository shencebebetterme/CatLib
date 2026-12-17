/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.GradedHilbert.TensorProduct
public import CatLib.Models.GradedHilbert.UnitaryModel

/-! # Unitary coherence in a real recoupling gauge

On products of three graded Hilbert spaces the matrix of the associator
has the recoupling blocks on the intermediate labels, and identity matrices
on the three external multiplicity spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionChannels
open scoped TensorProduct Matrix Classical
namespace CatLib.GradedHilbert
variable {I : Type} [Fintype I] [DecidableEq I] {N : FusionChannels I}

private theorem tensorHom_entry (N : FusionChannels I) {X Y X' Y' : GradedHilbert I}
    (f : X ⟶ X') (g : Y ⟶ Y') {a b a' b' d : I} (h : N.allows a b d) (h' : N.allows a' b' d)
    (i : X.index a) (j : Y.index b) (i' : X'.index a') (j' : Y'.index b') :
    block (InducedCategory.homMk (N.tensorHom f.hom g.hom) : tensor N X Y ⟶ tensor N X' Y') d
        ⟨⟨(a',b'),h'⟩,i',j'⟩ ⟨⟨(a,b),h⟩,i,j⟩ =
      coord X' (component f.hom a (X.basis a i)) i' * coord Y' (component g.hom b (Y.basis b j)) j' := by
  let c (z : Fiber (N.tensor X'.obj Y'.obj) d) : ℂ :=
    ((tensor N X' Y').basis d).repr z ⟨⟨(a',b'),h'⟩,i',j'⟩
  rw [block_apply, tensor_basis]
  exact (congrArg c (N.tensorHom_pure (X := X.obj) (Y := Y.obj) (X' := X'.obj) (Y' := Y'.obj)
      f.hom g.hom a b d (X.basis a i) (Y.basis b j))).trans (tensor_repr_pure N X' Y' h' _ _ _ _)

/-- A tensor product of arbitrary maps commutes with taking adjoints. -/
theorem dagger_tensorHom (N : FusionChannels I) {X Y X' Y' : GradedHilbert I}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    dagger (InducedCategory.homMk (N.tensorHom f.hom g.hom) :
      tensor N X Y ⟶ tensor N X' Y') =
    (InducedCategory.homMk (N.tensorHom (dagger f).hom (dagger g).hom) :
      tensor N X' Y' ⟶ tensor N X Y) := by
  classical
  apply block_ext
  intro d
  ext ⟨⟨⟨a,b⟩,hab⟩,i,j⟩ ⟨⟨⟨a',b'⟩,hab'⟩,i',j'⟩
  rw [block_dagger, Matrix.conjTranspose_apply,
    tensorHom_entry N f g hab hab' i j i' j',
    tensorHom_entry N (dagger f) (dagger g) hab' hab i' j' i j]
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      simp only [coord_same]
      erw [← block_apply f a i' i, ← block_apply g b j' j,
        ← block_apply (dagger f) a i i', ← block_apply (dagger g) b j j']
      simp [Matrix.conjTranspose_apply]
    · simp [coord, hb, Ne.symm hb]
  · simp [coord, ha, Ne.symm ha]

variable (A : N.Recoupling ℂ) (X Y Z : GradedHilbert I)

private theorem assocHom_entry {a b c d t a' b' c' y' : I}
    (ht : N.allows a b t) (hd : N.allows t c d)
    (hy : N.allows b' c' y') (hd' : N.allows a' y' d)
    (i : X.index a) (j : Y.index b) (k : Z.index c)
    (i' : X.index a') (j' : Y.index b') (k' : Z.index c') :
    block (InducedCategory.homMk (assocHom A X.obj Y.obj Z.obj) :
      tensor N (tensor N X Y) Z ⟶ tensor N X (tensor N Y Z)) d
      ⟨⟨(a',y'),hd'⟩,(i',⟨⟨(b',c'),hy⟩,j',k'⟩)⟩ ⟨⟨(t,c),hd⟩,(⟨⟨(a,b),ht⟩,i,j⟩,k)⟩ =
        A.F a b c d t y' * (coord X (X.basis a i) i' * (coord Y (Y.basis b j) j' * coord Z (Z.basis c k) k')) := by
  classical
  rw [block_apply, tensor_basis, tensor_basis]
  change (((tensor N X (tensor N Y Z)).basis d).repr (component (assocHom A X.obj Y.obj Z.obj) d _)) _ = _
  rw [assocHom_pure, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single y']
  · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [tensor_repr_pure N X (tensor N Y Z) hd', coord_same, tensor_repr_pure N Y Z hy]
  · intro y _ ne
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [tensor_repr_pure N X (tensor N Y Z) hd']
    simp [coord,ne]
  · simp

private theorem assocInv_entry {a b c d t a' b' c' y' : I}
    (ht : N.allows a b t) (hd : N.allows t c d)
    (hy : N.allows b' c' y') (hd' : N.allows a' y' d)
    (i : X.index a) (j : Y.index b) (k : Z.index c)
    (i' : X.index a') (j' : Y.index b') (k' : Z.index c') :
    block (InducedCategory.homMk (assocInv A X.obj Y.obj Z.obj) :
      tensor N X (tensor N Y Z) ⟶ tensor N (tensor N X Y) Z) d
      ⟨⟨(t,c),hd⟩,(⟨⟨(a,b),ht⟩,i,j⟩,k)⟩ ⟨⟨(a',y'),hd'⟩,(i',⟨⟨(b',c'),hy⟩,j',k'⟩)⟩ =
        A.F a' b' c' d t y' * ((coord X (X.basis a' i') i * coord Y (Y.basis b' j') j) * coord Z (Z.basis c' k') k) := by
  classical
  rw [block_apply, tensor_basis, tensor_basis]
  change (((tensor N (tensor N X Y) Z).basis d).repr (component (assocInv A X.obj Y.obj Z.obj) d _)) _ = _
  rw [assocInv_pure, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single t]
  · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [tensor_repr_pure N (tensor N X Y) Z hd, coord_same, tensor_repr_pure N X Y ht]
  · intro x _ ne
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [tensor_repr_pure N (tensor N X Y) Z hd]
    simp [coord,ne]
  · simp

/-- On every triple of Hilbert objects the recoupling associator is a unitary
isomorphism when all its coefficients are fixed by complex conjugation. -/
theorem dagger_associator (hreal : ∀ a b c d x y, star (A.F a b c d x y) = A.F a b c d x y) :
    dagger (InducedCategory.homMk (assocHom A X.obj Y.obj Z.obj) :
      tensor N (tensor N X Y) Z ⟶ tensor N X (tensor N Y Z)) =
      InducedCategory.homMk (assocInv A X.obj Y.obj Z.obj) := by
  classical
  apply block_ext
  intro d
  ext ⟨⟨⟨t,c⟩,hd⟩,⟨⟨⟨a,b⟩,ht⟩,i,j⟩,k⟩ ⟨⟨⟨a',y'⟩,hd'⟩,i',⟨⟨⟨b',c'⟩,hy⟩,j',k'⟩⟩
  rw [block_dagger, Matrix.conjTranspose_apply, assocHom_entry, assocInv_entry]
  simp only [coord_basis]
  by_cases hx : (⟨a,i⟩ : Σ l, X.index l) = ⟨a',i'⟩
  · cases hx
    by_cases hy : (⟨b,j⟩ : Σ l, Y.index l) = ⟨b',j'⟩
    · cases hy
      by_cases hz : (⟨c,k⟩ : Σ l, Z.index l) = ⟨c',k'⟩
      · cases hz
        simp [hreal]
      · simp [hz, Ne.symm hz]
    · simp [hy, Ne.symm hy]
  · simp [hx, Ne.symm hx]

omit [Fintype I] in
/-- The standard homogeneous unit generator has Hilbert norm one. -/
private theorem unit_basis (N : FusionChannels I) (u : (tensorUnit N).index N.unit) :
    (tensorUnit N).basis N.unit u = N.unitGenerator := by
  funext t
  change (Pi.basisFun ℂ (PLift (N.unit = N.unit)) u) t = 1
  rw [Pi.basisFun_apply, Subsingleton.elim t u, Pi.single_eq_same]

/-- The left tensor unitor identifies its orthonormal tensor basis with the
basis of the unchanged fiber. -/
theorem dagger_leftUnitor (N : FusionChannels I) (X : GradedHilbert I) :
    dagger (InducedCategory.homMk (N.leftUnitor X.obj).hom :
      tensor N (tensorUnit N) X ⟶ X) =
      InducedCategory.homMk (N.leftUnitor X.obj).inv := by
  classical
  apply block_ext
  intro d
  ext ⟨⟨⟨a,b⟩,h⟩,u,j⟩ i
  obtain rfl : N.unit = a := u.down
  obtain rfl : b = d := by simpa [N.unit_left] using h
  rw [block_dagger, Matrix.conjTranspose_apply, block_apply, block_apply, tensor_basis, unit_basis]
  change star (((X.basis b).repr (component (N.leftUnitorHom X.obj) b _)) i) =
    (((tensor N (tensorUnit N) X).basis b).repr
      (N.pure _ X.obj N.unit b b N.unitGenerator (X.basis b i))) _
  rw [N.leftUnitorHom_pure, N.unitCoeff_generator, one_smul, tensor_repr_pure,
    ← unit_basis N u, coord_same, coord_same]
  simp [Finsupp.single_apply, eq_comm]

/-- The right tensor unitor is also unitary. -/
theorem dagger_rightUnitor (N : FusionChannels I) (X : GradedHilbert I) :
    dagger (InducedCategory.homMk (N.rightUnitor X.obj).hom :
      tensor N X (tensorUnit N) ⟶ X) =
      InducedCategory.homMk (N.rightUnitor X.obj).inv := by
  classical
  apply block_ext
  intro d
  ext ⟨⟨⟨a,b⟩,h⟩,j,u⟩ i
  obtain rfl : N.unit = b := u.down
  obtain rfl : a = d := by simpa [N.unit_right] using h
  rw [block_dagger, Matrix.conjTranspose_apply, block_apply, block_apply, tensor_basis, unit_basis]
  change star (((X.basis a).repr (component (N.rightUnitorHom X.obj) a _)) i) =
    (((tensor N X (tensorUnit N)).basis a).repr
      (N.pure X.obj _ a N.unit a (X.basis a i) N.unitGenerator)) _
  rw [N.rightUnitorHom_pure, N.unitCoeff_generator, one_smul, tensor_repr_pure,
    ← unit_basis N u, coord_same, coord_same]
  simp [Finsupp.single_apply, eq_comm]

/-- Every complex recoupling system in a real orthogonal gauge affords a
unitary tensor model for its actual category of graded spaces. -/
def ofRealRecoupling {N : FusionChannels I} (A : N.Recoupling ℂ)
    (hreal : ∀ a b c d x y, star (A.F a b c d x y) = A.F a b c d x y) :
    UnitaryModel A.Space where
  Label := I
  finiteLabel := inferInstance
  monoidal := monoidal A
  equivalence := (toRecoupling A).asEquivalence
  additive := { map_add := rfl }
  linear := { map_smul := fun _ _ => rfl }
  strongMonoidal := forget_monoidal A
  tensor_dagger := dagger_tensorHom N
  associator_dagger := fun X Y Z => dagger_associator A X Y Z hreal
  leftUnitor_dagger := dagger_leftUnitor N
  rightUnitor_dagger := dagger_rightUnitor N

end CatLib.GradedHilbert
