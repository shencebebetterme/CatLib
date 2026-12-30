/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Hilbert
public import CatLib.Models.GradedHilbert.UnitaryModel

/-! # Adjoint coherence for weighted fusion channels

The forward and reverse recoupling blocks are expressed in orthonormal
tensor bases. The factors rescaling a binary vertex multiply along a path.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionChannels
open scoped TensorProduct Matrix Classical
namespace CatLib.FusionMultiplicity.Hilbert
open GradedHilbert
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  {N : Rules I M} (w : I → I → I → ℂˣ)

/-- Independent vertex slots are orthogonal, and their weights cancel for tensor products of maps. -/
theorem dagger_tensorHom {X Y X' Y' : GradedHilbert I} (f : X ⟶ X') (g : Y ⟶ Y') :
    dagger (InducedCategory.homMk (N.tensorHom (forget.map f) (forget.map g)) :
      tensor N w X Y ⟶ tensor N w X' Y') =
    (InducedCategory.homMk (N.tensorHom (GradedHilbert.forget.map (dagger f)) (GradedHilbert.forget.map (dagger g))) :
      tensor N w X' Y' ⟶ tensor N w X Y) := by
  classical
  apply block_ext
  intro d
  ext ⟨⟨⟨a,b,s⟩,hab⟩,i,j⟩ ⟨⟨⟨a',b',s'⟩,hab'⟩,i',j'⟩
  rw [block_dagger, Matrix.conjTranspose_apply, block_apply, block_apply, tensor_basis, tensor_basis]
  simp only [GradedHilbert.forget, inducedFunctor_map, InducedCategory.homMk_hom, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  erw [N.tensorHom_pure (GradedHilbert.forget.map f) (GradedHilbert.forget.map g) a b d s,
    N.tensorHom_pure (GradedHilbert.forget.map (dagger f)) (GradedHilbert.forget.map (dagger g)) a' b' d s',
    tensor_repr_pure N w X' Y' hab', tensor_repr_pure N w X Y hab]
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      by_cases hs : s = s'
      · subst s'
        simp only [coord_same, ite_true, eq_self, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
        erw [← block_apply f a i' i, ← block_apply g b j' j, ← block_apply (dagger f) a i i',
          ← block_apply (dagger g) b j j']
        simp [Matrix.conjTranspose_apply]
      · simp [hs, Ne.symm hs]
    · simp [coord, hb, Ne.symm hb]
  · simp [coord, ha, Ne.symm ha]

/-- Ratio of the lengths of the left and right basis vectors. -/
abbrev pathRatio (a b c d t a' b' c' y' : I) : ℂ :=
  ((w a b t : ℂ) * w t c d) / ((w b' c' y' : ℂ) * w a' y' d)

variable (A : N.Recoupling ℂ) (X Y Z : GradedHilbert I)

private theorem assocHom_entry {a b c d t a' b' c' y' : I} {s r s' r' : M}
    (ht : N.allows a b t s) (hd : N.allows t c d r)
    (hy : N.allows b' c' y' s') (hd' : N.allows a' y' d r')
    (i : X.index a) (j : Y.index b) (k : Z.index c)
    (i' : X.index a') (j' : Y.index b') (k' : Z.index c') :
    block (InducedCategory.homMk (Rules.assocHom A X.obj Y.obj Z.obj) :
      tensor N w (tensor N w X Y) Z ⟶ tensor N w X (tensor N w Y Z)) d
      ⟨⟨(a',y',r'),hd'⟩,(i',⟨⟨(b',c',s'),hy⟩,j',k'⟩)⟩ ⟨⟨(t,c,r),hd⟩,(⟨⟨(a,b,s),ht⟩,i,j⟩,k)⟩ =
        pathRatio w a b c d t a' b' c' y' * A.F a b c d (t,s,r) (y',s',r') *
          (coord X (X.basis a i) i' * coord Y (Y.basis b j) j' * coord Z (Z.basis c k) k') := by
  classical
  rw [block_apply, tensor_basis, tensor_basis]
  simp only [GradedHilbert.forget, inducedFunctor_map, InducedCategory.homMk_hom, map_smul,
    LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
  erw [Rules.assocHom_pure A X.obj Y.obj Z.obj a b c d t s r, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (y',s',r')]
  · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    erw [tensor_repr_pure N w X (tensor N w Y Z) hd', coord_same, tensor_repr_pure N w Y Z hy]
    simp only [ite_true, pathRatio, div_eq_mul_inv, mul_inv_rev, eq_self]
    ring
  · rintro ⟨y,v,u⟩ _ ne
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    erw [tensor_repr_pure N w X (tensor N w Y Z) hd']
    by_cases h : y = y'
    · subst y'
      erw [coord_same, tensor_repr_pure N w Y Z hy]
      by_cases hv : v = s'
      · subst v
        have hu : u ≠ r' := fun eq => ne (by simp [eq])
        simp [hu]
      · simp [hv]
    · simp [coord, h]
  · simp

private theorem assocInv_entry {a b c d t a' b' c' y' : I} {s r s' r' : M}
    (ht : N.allows a b t s) (hd : N.allows t c d r)
    (hy : N.allows b' c' y' s') (hd' : N.allows a' y' d r')
    (i : X.index a) (j : Y.index b) (k : Z.index c)
    (i' : X.index a') (j' : Y.index b') (k' : Z.index c') :
    block (InducedCategory.homMk (Rules.assocInv A X.obj Y.obj Z.obj) :
      tensor N w X (tensor N w Y Z) ⟶ tensor N w (tensor N w X Y) Z) d
      ⟨⟨(t,c,r),hd⟩,(⟨⟨(a,b,s),ht⟩,i,j⟩,k)⟩ ⟨⟨(a',y',r'),hd'⟩,(i',⟨⟨(b',c',s'),hy⟩,j',k'⟩)⟩ =
        (pathRatio w a b c d t a' b' c' y')⁻¹ * A.G a' b' c' d (t,s,r) (y',s',r') *
          (coord X (X.basis a' i') i * coord Y (Y.basis b' j') j * coord Z (Z.basis c' k') k) := by
  classical
  rw [block_apply, tensor_basis, tensor_basis]
  simp only [GradedHilbert.forget, inducedFunctor_map, InducedCategory.homMk_hom, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  erw [Rules.assocInv_pure A X.obj Y.obj Z.obj a' b' c' d y' s' r', map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (t,s,r)]
  · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    erw [tensor_repr_pure N w (tensor N w X Y) Z hd, coord_same, tensor_repr_pure N w X Y ht]
    simp only [ite_true, pathRatio, div_eq_mul_inv, mul_inv_rev, inv_inv, eq_self]
    ring
  · rintro ⟨y,v,u⟩ _ ne
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    erw [tensor_repr_pure N w (tensor N w X Y) Z hd]
    by_cases h : y = t
    · subst y
      erw [coord_same, tensor_repr_pure N w X Y ht]
      by_cases hv : v = s
      · subst v
        have hu : u ≠ r := fun eq => ne (by simp [eq])
        simp [hu]
      · simp [hv]
    · simp [coord, h]
  · simp

/-- On every triple of Hilbert objects the recoupling associator is a unitary
isomorphism when all its coefficients are fixed by complex conjugation. -/
theorem dagger_associator (adj : ∀ a b c d (p q : Path I M),
    star (pathRatio w a b c d p.1 a b c q.1 * A.F a b c d p q) =
      (pathRatio w a b c d p.1 a b c q.1)⁻¹ * A.G a b c d p q) :
    dagger (InducedCategory.homMk (Rules.assocHom A X.obj Y.obj Z.obj) :
      tensor N w (tensor N w X Y) Z ⟶ tensor N w X (tensor N w Y Z)) =
      InducedCategory.homMk (Rules.assocInv A X.obj Y.obj Z.obj) := by
  classical
  apply block_ext
  intro d
  ext ⟨⟨⟨t,c,r⟩,hd⟩,⟨⟨⟨a,b,s⟩,ht⟩,i,j⟩,k⟩ ⟨⟨⟨a',y',r'⟩,hd'⟩,i',⟨⟨⟨b',c',s'⟩,hy⟩,j',k'⟩⟩
  rw [block_dagger, Matrix.conjTranspose_apply, assocHom_entry, assocInv_entry]
  simp only [coord_basis]
  by_cases hx : (⟨a,i⟩ : Σ l, X.index l) = ⟨a',i'⟩
  · cases hx
    by_cases hy : (⟨b,j⟩ : Σ l, Y.index l) = ⟨b',j'⟩
    · cases hy
      by_cases hz : (⟨c,k⟩ : Σ l, Z.index l) = ⟨c',k'⟩
      · cases hz
        simpa only [ite_true, mul_one, eq_self] using adj a b c d (t,s,r) (y',s',r')
      · simp [hz, Ne.symm hz]
    · simp [hy, Ne.symm hy]
  · simp [hx, Ne.symm hx]

omit [Fintype I] [Fintype M] in
/-- The standard homogeneous unit generator has Hilbert norm one. -/
private theorem unit_basis (N : Rules I M) (u : (tensorUnit N).index N.unit) :
    (tensorUnit N).basis N.unit u = N.unitGenerator := by
  funext t
  change (Pi.basisFun ℂ (PLift (N.unit = N.unit)) u) t = 1
  rw [Pi.basisFun_apply, Subsingleton.elim t u, Pi.single_eq_same]

/-- The left tensor unitor identifies its orthonormal tensor basis with the
basis of the unchanged fiber. -/
theorem dagger_leftUnitor (N : Rules I M) (hl : ∀ a, w N.unit a a = 1) (X : GradedHilbert I) :
    dagger (InducedCategory.homMk (N.leftUnitor X.obj).hom :
      tensor N w (tensorUnit N) X ⟶ X) =
      InducedCategory.homMk (N.leftUnitor X.obj).inv := by
  classical
  apply block_ext
  intro d
  ext ⟨⟨⟨a,b,s⟩,h⟩,u,j⟩ i
  obtain rfl : N.unit = a := u.down
  obtain ⟨rfl,rfl⟩ : b = d ∧ s = N.unitSlot := by simpa [N.unit_left] using h
  rw [block_dagger, Matrix.conjTranspose_apply, block_apply, block_apply, tensor_basis, unit_basis, hl, Units.val_one, one_smul]
  change star (((X.basis b).repr (component (N.leftUnitorHom X.obj) b _)) i) =
    (((tensor N w (tensorUnit N) X).basis b).repr
      (N.pure _ X.obj N.unit b b N.unitSlot N.unitGenerator (X.basis b i))) _
  rw [N.leftUnitorHom_pure, N.unitCoeff_generator, one_smul, tensor_repr_pure,
    ← unit_basis N u, coord_same, coord_same]
  simp [Finsupp.single_apply, eq_comm, *]

/-- The right tensor unitor is also unitary. -/
theorem dagger_rightUnitor (N : Rules I M) (hr : ∀ a, w a N.unit a = 1) (X : GradedHilbert I) :
    dagger (InducedCategory.homMk (N.rightUnitor X.obj).hom :
      tensor N w X (tensorUnit N) ⟶ X) =
      InducedCategory.homMk (N.rightUnitor X.obj).inv := by
  classical
  apply block_ext
  intro d
  ext ⟨⟨⟨a,b,s⟩,h⟩,j,u⟩ i
  obtain rfl : N.unit = b := u.down
  obtain ⟨rfl,rfl⟩ : a = d ∧ s = N.unitSlot := by simpa [N.unit_right] using h
  rw [block_dagger, Matrix.conjTranspose_apply, block_apply, block_apply, tensor_basis, unit_basis, hr, Units.val_one, one_smul]
  change star (((X.basis a).repr (component (N.rightUnitorHom X.obj) a _)) i) =
    (((tensor N w X (tensorUnit N)).basis a).repr
      (N.pure X.obj _ a N.unit a N.unitSlot (X.basis a i) N.unitGenerator)) _
  rw [N.rightUnitorHom_pure, N.unitCoeff_generator, one_smul, tensor_repr_pure,
    ← unit_basis N u, coord_same, coord_same]
  simp [Finsupp.single_apply, eq_comm, *]

/-- A normalized weighted recoupling gives a unitary tensor model for its actual fusion category. -/
def ofWeightedRecoupling
    (hl : ∀ a, w N.unit a a = 1) (hr : ∀ a, w a N.unit a = 1)
    (adj : ∀ a b c d (p q : Path I M),
      star (pathRatio w a b c d p.1 a b c q.1 * A.F a b c d p q) =
        (pathRatio w a b c d p.1 a b c q.1)⁻¹ * A.G a b c d p q) :
    UnitaryModel A.Space where
  Label := I
  finiteLabel := inferInstance
  monoidal := monoidal w A
  equivalence := (toRecoupling A).asEquivalence
  additive := { map_add := rfl }
  linear := { map_smul := fun _ _ => rfl }
  strongMonoidal := forget_monoidal w A
  tensor_dagger := dagger_tensorHom w
  associator_dagger := fun X Y Z => dagger_associator w A X Y Z adj
  leftUnitor_dagger := dagger_leftUnitor w N hl
  rightUnitor_dagger := dagger_rightUnitor w N hr

/-- When the channel bases are orthonormal, the inverse coefficients are
exactly the conjugates of the forward coefficients in the same slots. -/
def ofOrthonormalRecoupling (adj : ∀ a b c d (p q : Path I M),
    star (A.F a b c d p q) = A.G a b c d p q) : UnitaryModel A.Space :=
  ofWeightedRecoupling (fun _ _ _ => 1) A (fun _ => rfl) (fun _ => rfl)
    (fun a b c d p q => by simpa [pathRatio] using adj a b c d p q)

end CatLib.FusionMultiplicity.Hilbert
