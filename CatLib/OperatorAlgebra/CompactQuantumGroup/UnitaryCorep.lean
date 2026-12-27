/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.CompactQuantumGroup.Convolution

public import CatLib.LinearAlgebra.Matrix.FinKronecker
public import CatLib.OperatorAlgebra.CompactQuantumGroup.Basic
public import CatLib.CategoryTheory.Dagger.Linear
public import CatLib.TensorCategory.Unitary.Functor
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Data.Matrix.Block
public import CatLib.LinearAlgebra.MatrixFamily.Intertwiner

@[expose] public section
namespace CatLib

/-!
# Finite-dimensional unitary corepresentations

A unitary corepresentation of dimension `m` of a compact matrix quantum group is a unitary
`v ∈ M_m(A)` with `Δ v_ij = ∑ k, v_ik ⊗ v_kj`.  With intertwiners as morphisms these form a
`ℂ`-linear monoidal dagger category: the tensor product of `v` and `w` has the entries
`(v ⊗ w)_(i,k),(j,l) = v_ij w_kl`, and the dagger is the conjugate transpose.

## Main definitions

* `UnitaryCorep G`: the category of finite-dimensional unitary corepresentations.
* `UnitaryCorep.fundamental G`, `UnitaryCorep.directSum`, `UnitaryCorep.IsIrreducible`.
* `CompactMatrixQuantumGroup.IsMonoidallyEquivalent G H`: unitary monoidal equivalence of the
  categories of finite-dimensional unitary corepresentations.
-/

noncomputable section

open CategoryTheory MonoidalCategory Matrix

universe u

variable {n : ℕ}

/-- A finite-dimensional unitary corepresentation of a compact matrix quantum group: a unitary
`v ∈ M_m(A)` with `Δ v_ij = ∑ k, v_ik ⊗ v_kj`.

See more: bdv-ergodic-coactions-with p.5
Convention: the Hilbert space is `ℂ^m` with its standard basis; dimension `0` is allowed; the quantum group is a compact matrix quantum group. -/
structure UnitaryCorep (G : CompactMatrixQuantumGroup.{u} n) where
  /-- The dimension. -/
  dim : ℕ
  /-- The matrix of coefficients. -/
  mat : Matrix (Fin dim) (Fin dim) G.carrier
  /-- The coefficient matrix is a unitary corepresentation. -/
  corep : CompactMatrixQuantumGroup.IsUnitaryCorepMatrix G.comul mat

namespace UnitaryCorep

variable {G : CompactMatrixQuantumGroup.{u} n}

/-- The space of intertwiners of the underlying matrices. -/
abbrev intertwiners (V W : UnitaryCorep G) := MatrixFamily.intertwiners V.mat W.mat

/-- Morphisms of corepresentations are intertwiners. -/
instance : Category (UnitaryCorep G) where
  Hom V W := intertwiners V W
  id V := ⟨1, MatrixFamily.one_mem_intertwiners V.mat⟩
  comp f g := ⟨g.1 * f.1, MatrixFamily.mul_mem_intertwiners g.2 f.2⟩
  id_comp _ := Subtype.ext (Matrix.mul_one _)
  comp_id _ := Subtype.ext (Matrix.one_mul _)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _).symm

/-- The matrix of an intertwiner. -/
def Hom.matrix {V W : UnitaryCorep G} (f : V ⟶ W) : Matrix (Fin W.dim) (Fin V.dim) ℂ := f.1

/-- An intertwiner from a matrix. -/
def homMk {V W : UnitaryCorep G} (T : Matrix (Fin W.dim) (Fin V.dim) ℂ)
    (h : T ∈ intertwiners V W) : V ⟶ W :=
  ⟨T, h⟩

@[ext]
theorem hom_ext {V W : UnitaryCorep G} {f g : V ⟶ W} (h : Hom.matrix f = Hom.matrix g) : f = g :=
  Subtype.ext h

@[simp]
theorem matrix_homMk {V W : UnitaryCorep G} (T : Matrix (Fin W.dim) (Fin V.dim) ℂ)
    (h : T ∈ intertwiners V W) : Hom.matrix (homMk T h) = T := rfl

theorem Hom.comm {V W : UnitaryCorep G} (f : V ⟶ W) :
    MatrixFamily.scalarMat G.carrier (Hom.matrix f) * V.mat = W.mat * MatrixFamily.scalarMat G.carrier (Hom.matrix f) := f.2

@[simp]
theorem matrix_id (V : UnitaryCorep G) : Hom.matrix (𝟙 V) = 1 := rfl

@[simp]
theorem matrix_comp {U V W : UnitaryCorep G} (f : U ⟶ V) (g : V ⟶ W) :
    Hom.matrix (f ≫ g) = Hom.matrix g * Hom.matrix f := rfl

instance : Preadditive (UnitaryCorep G) where
  homGroup V W := inferInstanceAs (AddCommGroup (intertwiners V W))
  add_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Matrix.add_mul _ _ _)

instance : Linear ℂ (UnitaryCorep G) where
  homModule V W := inferInstanceAs (Module ℂ (intertwiners V W))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Matrix.smul_mul _ _ _)

@[simp]
theorem matrix_add {V W : UnitaryCorep G} (f g : V ⟶ W) :
    Hom.matrix (f + g) = Hom.matrix f + Hom.matrix g := rfl

@[simp]
theorem matrix_smul {V W : UnitaryCorep G} (c : ℂ) (f : V ⟶ W) :
    Hom.matrix (c • f) = c • Hom.matrix f := rfl

@[simp]
theorem matrix_zero (V W : UnitaryCorep G) : Hom.matrix (0 : V ⟶ W) = 0 := rfl

instance : DaggerCategory (UnitaryCorep G) where
  dagger {V W} f := homMk (Hom.matrix f).conjTranspose
    (MatrixFamily.conjTranspose_mem_intertwiners V.corep.mem_unitary W.corep.mem_unitary f.2)
  dagger_id _ := hom_ext Matrix.conjTranspose_one
  dagger_comp _ _ := hom_ext (Matrix.conjTranspose_mul _ _)
  dagger_dagger _ := hom_ext (Matrix.conjTranspose_conjTranspose _)

instance : DaggerLinear (UnitaryCorep G) where
  add _ _ := hom_ext (Matrix.conjTranspose_add _ _)
  smul _ _ := hom_ext (Matrix.conjTranspose_smul _ _)

@[simp]
theorem matrix_dagger {V W : UnitaryCorep G} (f : V ⟶ W) :
    Hom.matrix (dagger f) = (Hom.matrix f).conjTranspose := rfl

/-- The cast between equal dimensions intertwines corepresentations with the same matrix. -/
theorem castMat_mem_intertwiners {V W : UnitaryCorep G} (h : V.dim = W.dim)
    (hm : V.mat = W.mat.submatrix (Fin.cast h) (Fin.cast h)) :
    castMat h ∈ intertwiners V W := by
  rw [intertwiners, MatrixFamily.mem_intertwiners, MatrixFamily.scalarMat, castMat_map]
  exact castMat_mul_eq_mul_castMat h h _ _ hm

/-- The isomorphism of two corepresentations whose matrices agree after identifying the
dimensions. -/
def castIso {V W : UnitaryCorep G} (h : V.dim = W.dim)
    (hm : V.mat = W.mat.submatrix (Fin.cast h) (Fin.cast h)) : V ≅ W where
  hom := homMk (castMat h) (castMat_mem_intertwiners h hm)
  inv := homMk (castMat h.symm) (castMat_mem_intertwiners h.symm (by
    rw [hm, Matrix.submatrix_submatrix]
    ext i j
    simp))
  hom_inv_id := hom_ext (by simp [castMat_mul_castMat, castMat_rfl])
  inv_hom_id := hom_ext (by simp [castMat_mul_castMat, castMat_rfl])

@[simp]
theorem matrix_castIso_hom {V W : UnitaryCorep G} (h : V.dim = W.dim)
    (hm : V.mat = W.mat.submatrix (Fin.cast h) (Fin.cast h)) :
    Hom.matrix (castIso h hm).hom = castMat h := rfl

@[simp]
theorem matrix_castIso_inv {V W : UnitaryCorep G} (h : V.dim = W.dim)
    (hm : V.mat = W.mat.submatrix (Fin.cast h) (Fin.cast h)) :
    Hom.matrix (castIso h hm).inv = castMat h.symm := rfl

theorem finKron_mem_unitary {R : Type*} [Semiring R] [StarRing R] {a b : ℕ}
    {V : Matrix (Fin a) (Fin a) R} {W : Matrix (Fin b) (Fin b) R}
    (hV : V ∈ unitary (Matrix (Fin a) (Fin a) R)) (hW : W ∈ unitary (Matrix (Fin b) (Fin b) R)) :
    finKron V W ∈ unitary (Matrix (Fin (a * b)) (Fin (a * b)) R) := by
  rw [finKron, Matrix.reindex_apply, Matrix.submatrix_equiv_mem_unitary]
  exact Matrix.kronecker_mem_unitary hV hW

theorem comul_finKron (V W : UnitaryCorep G) (p q : Fin (V.dim * W.dim)) :
    G.comul (finKron V.mat W.mat p q) =
      ∑ r, CStarMinTensor.tmul (finKron V.mat W.mat p r) (finKron V.mat W.mat r q) := by
  exact CompactMatrixQuantumGroup.Haar.IsComulMat.reindex
    (CompactMatrixQuantumGroup.Haar.IsComulMat.kronecker V.corep.comul_apply W.corep.comul_apply)
    finProdFinEquiv p q

/-- The tensor product `v ⊗ w`, with entries `(v ⊗ w)_(i,k),(j,l) = v_ij w_kl`.

See more: bdv-ergodic-coactions-with p.5
Convention: the pairs of indices are numbered row-major. -/
def tensor (V W : UnitaryCorep G) : UnitaryCorep G where
  dim := V.dim * W.dim
  mat := finKron V.mat W.mat
  corep := ⟨finKron_mem_unitary V.corep.mem_unitary W.corep.mem_unitary, comul_finKron V W⟩

theorem comul_one (i j : Fin 1) : G.comul ((1 : Matrix (Fin 1) (Fin 1) G.carrier) i j) =
    ∑ k, CStarMinTensor.tmul ((1 : Matrix (Fin 1) (Fin 1) G.carrier) i k)
      ((1 : Matrix (Fin 1) (Fin 1) G.carrier) k j) := by
  rw [Subsingleton.elim i j, Fintype.sum_subsingleton _ j]
  simp [CStarMinTensor.tmul_one_one]

/-- The trivial one-dimensional corepresentation `1`.

See more: bdv-ergodic-coactions-with p.6 -/
def trivial (G : CompactMatrixQuantumGroup.{u} n) : UnitaryCorep G where
  dim := 1
  mat := 1
  corep := ⟨one_mem _, comul_one⟩

theorem finKron_intertwine {a b c d : ℕ} {S : Matrix (Fin b) (Fin a) ℂ}
    {T : Matrix (Fin d) (Fin c) ℂ} {v : Matrix (Fin a) (Fin a) G.carrier}
    {v' : Matrix (Fin b) (Fin b) G.carrier} {w : Matrix (Fin c) (Fin c) G.carrier}
    {w' : Matrix (Fin d) (Fin d) G.carrier} (hS : MatrixFamily.scalarMat G.carrier S * v = v' * MatrixFamily.scalarMat G.carrier S)
    (hT : MatrixFamily.scalarMat G.carrier T * w = w' * MatrixFamily.scalarMat G.carrier T) :
    MatrixFamily.scalarMat G.carrier (finKron S T) * finKron v w = finKron v' w' * MatrixFamily.scalarMat G.carrier (finKron S T) := by
  rw [MatrixFamily.scalarMat, finKron_map, finKron_mul_finKron, finKron_mul_finKron]
  · change
      finKron (MatrixFamily.scalarMat G.carrier S * v) (MatrixFamily.scalarMat G.carrier T * w) = finKron (v' * MatrixFamily.scalarMat G.carrier S) (w' * MatrixFamily.scalarMat G.carrier T)
    rw [hS, hT]
  · exact fun i j k l => Algebra.commute_algebraMap_right _ _
  · exact fun i j k l => Algebra.commute_algebraMap_left _ _

theorem finKron_mem_intertwiners {V V' W W' : UnitaryCorep G} (f : V ⟶ V') (g : W ⟶ W') :
    finKron (Hom.matrix f) (Hom.matrix g) ∈ intertwiners (V.tensor W) (V'.tensor W') :=
  finKron_intertwine (Hom.comm f) (Hom.comm g)

instance : MonoidalCategoryStruct (UnitaryCorep G) where
  tensorObj := tensor
  tensorHom f g := homMk (finKron (Hom.matrix f) (Hom.matrix g)) (finKron_mem_intertwiners f g)
  whiskerLeft V _ _ f :=
    homMk (finKron (Hom.matrix (𝟙 V)) (Hom.matrix f)) (finKron_mem_intertwiners (𝟙 V) f)
  whiskerRight f V :=
    homMk (finKron (Hom.matrix f) (Hom.matrix (𝟙 V))) (finKron_mem_intertwiners f (𝟙 V))
  tensorUnit := trivial G
  associator U V W := castIso (mul_assoc U.dim V.dim W.dim) (finKron_assoc _ _ _)
  leftUnitor V := castIso (one_mul V.dim) (one_finKron _)
  rightUnitor V := castIso (mul_one V.dim) (finKron_one _)

@[simp]
theorem tensorObj_dim (V W : UnitaryCorep G) : (V ⊗ W).dim = V.dim * W.dim := rfl

@[simp]
theorem tensorUnit_dim : (𝟙_ (UnitaryCorep G)).dim = 1 := rfl

theorem tensorObj_mat (V W : UnitaryCorep G) : (V ⊗ W).mat = finKron V.mat W.mat := rfl

@[simp]
theorem matrix_tensorHom {V V' W W' : UnitaryCorep G} (f : V ⟶ V') (g : W ⟶ W') :
    Hom.matrix (f ⊗ₘ g) = finKron (Hom.matrix f) (Hom.matrix g) := rfl

@[simp]
theorem matrix_whiskerLeft (V : UnitaryCorep G) {W W' : UnitaryCorep G} (f : W ⟶ W') :
    Hom.matrix (V ◁ f) = finKron 1 (Hom.matrix f) := rfl

@[simp]
theorem matrix_whiskerRight {V V' : UnitaryCorep G} (f : V ⟶ V') (W : UnitaryCorep G) :
    Hom.matrix (f ▷ W) = finKron (Hom.matrix f) 1 := rfl

@[simp]
theorem matrix_associator_hom (U V W : UnitaryCorep G) :
    Hom.matrix (α_ U V W).hom = castMat (mul_assoc U.dim V.dim W.dim) := rfl

@[simp]
theorem matrix_associator_inv (U V W : UnitaryCorep G) :
    Hom.matrix (α_ U V W).inv = castMat (mul_assoc U.dim V.dim W.dim).symm := rfl

@[simp]
theorem matrix_leftUnitor_hom (V : UnitaryCorep G) :
    Hom.matrix (λ_ V).hom = castMat (one_mul V.dim) := rfl

@[simp]
theorem matrix_rightUnitor_hom (V : UnitaryCorep G) :
    Hom.matrix (ρ_ V).hom = castMat (mul_one V.dim) := rfl

/-- A morphism whose matrix is the cast between two equal dimensions, as the structural
isomorphisms are. -/
def IsCastHom {V W : UnitaryCorep G} (f : V ⟶ W) : Prop :=
  ∃ h : V.dim = W.dim, Hom.matrix f = castMat h

theorem IsCastHom.unique {V W : UnitaryCorep G} {f g : V ⟶ W} (hf : IsCastHom f)
    (hg : IsCastHom g) : f = g := by
  obtain ⟨h, hf⟩ := hf
  obtain ⟨h', hg⟩ := hg
  exact hom_ext (hf.trans hg.symm)

theorem IsCastHom.comp {U V W : UnitaryCorep G} {f : U ⟶ V} {g : V ⟶ W} (hf : IsCastHom f)
    (hg : IsCastHom g) : IsCastHom (f ≫ g) := by
  obtain ⟨h, hf⟩ := hf
  obtain ⟨h', hg⟩ := hg
  exact ⟨h.trans h', by rw [matrix_comp, hf, hg, castMat_mul_castMat]⟩

theorem IsCastHom.tensor {V V' W W' : UnitaryCorep G} {f : V ⟶ V'} {g : W ⟶ W'}
    (hf : IsCastHom f) (hg : IsCastHom g) : IsCastHom (f ⊗ₘ g) := by
  obtain ⟨h, hf⟩ := hf
  obtain ⟨h', hg⟩ := hg
  exact ⟨congrArg₂ (· * ·) h h',
    ((matrix_tensorHom f g).trans (congrArg₂ finKron hf hg)).trans (castMat_finKron_castMat h h')⟩

theorem isCastHom_id (V : UnitaryCorep G) : IsCastHom (𝟙 V) := ⟨rfl, castMat_rfl.symm⟩

theorem isCastHom_associator (U V W : UnitaryCorep G) : IsCastHom (α_ U V W).hom :=
  ⟨mul_assoc U.dim V.dim W.dim, rfl⟩

instance : MonoidalCategory (UnitaryCorep G) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun V W => hom_ext (finKron_one_one (R := ℂ) (a := V.dim) (c := W.dim)))
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => hom_ext
      (finKron_mul_finKron _ _ _ _ fun _ _ _ _ => Commute.all _ _))
    (associator_naturality := fun f₁ f₂ f₃ => hom_ext
      (castMat_mul_eq_mul_castMat _ _ _ _ (finKron_assoc _ _ _)))
    (leftUnitor_naturality := fun f => hom_ext
      (castMat_mul_eq_mul_castMat _ _ _ _ (one_finKron _)))
    (rightUnitor_naturality := fun f => hom_ext
      (castMat_mul_eq_mul_castMat _ _ _ _ (finKron_one _)))
    (pentagon := fun U V W X => IsCastHom.unique
      (((isCastHom_associator U V W).tensor (isCastHom_id X)).comp
        ((isCastHom_associator U (V ⊗ W) X).comp
          ((isCastHom_id U).tensor (isCastHom_associator V W X))))
      ((isCastHom_associator (U ⊗ V) W X).comp (isCastHom_associator U V (W ⊗ X))))
    (triangle := fun V W => IsCastHom.unique
      ((isCastHom_associator V (𝟙_ (UnitaryCorep G)) W).comp
        ((isCastHom_id V).tensor ⟨one_mul W.dim, matrix_leftUnitor_hom W⟩))
      (IsCastHom.tensor ⟨mul_one V.dim, matrix_rightUnitor_hom V⟩ (isCastHom_id W)))

instance : MonoidalPreadditive (UnitaryCorep G) where
  whiskerLeft_zero := hom_ext (finKron_zero _)
  zero_whiskerRight := hom_ext (zero_finKron _)
  whiskerLeft_add _ _ := hom_ext (finKron_add _ _ _)
  add_whiskerRight _ _ := hom_ext (add_finKron _ _ _)

instance : MonoidalLinear ℂ (UnitaryCorep G) where
  whiskerLeft_smul _ {_ _} r _ := hom_ext (finKron_smul r _ _)
  smul_whiskerRight r {_ _} _ _ := hom_ext (smul_finKron r _ _)

/-- The fundamental corepresentation, given by the fundamental matrix.

See more: bdv-ergodic-coactions-with p.20 -/
def fundamental (G : CompactMatrixQuantumGroup.{u} n) : UnitaryCorep G where
  dim := n
  mat := G.fund
  corep := ⟨G.fund_mem_unitary, G.comul_fund⟩

theorem reindex_blockDiagonal'_mem_unitary {N : ℕ} {d : Fin N → ℕ}
    (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) G.carrier)
    (h : ∀ i, M i ∈ unitary (Matrix (Fin (d i)) (Fin (d i)) G.carrier)) :
    (Matrix.blockDiagonal' M).reindex finSigmaFinEquiv finSigmaFinEquiv ∈
      unitary (Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) G.carrier) := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
  · rw [Matrix.star_eq_conjTranspose, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.blockDiagonal'_conjTranspose, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal'_mul]
    simp only [fun i => show (M i).conjTranspose * M i = 1 from (Unitary.mem_iff.1 (h i)).1,
      fun i => show M i * (M i).conjTranspose = 1 from (Unitary.mem_iff.1 (h i)).2]
    exact (congrArg (fun K => Matrix.submatrix K _ _) Matrix.blockDiagonal'_one).trans
      (Matrix.submatrix_one_equiv _)

theorem comul_blockDiagonal {N : ℕ} (V : Fin N → UnitaryCorep G) (p q : Fin (∑ i, (V i).dim)) :
    letI M := (Matrix.blockDiagonal' fun i => (V i).mat).reindex finSigmaFinEquiv finSigmaFinEquiv
    G.comul (M p q) = ∑ r, CStarMinTensor.tmul (M p r) (M r q) := by
  obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective p
  obtain ⟨⟨j, l⟩, rfl⟩ := finSigmaFinEquiv.surjective q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finSigmaFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ i) h)]
  · by_cases hij : i = j
    · subst hij
      rw [Matrix.blockDiagonal'_apply_eq, (V i).corep.comul_apply]
      simp only [Matrix.blockDiagonal'_apply_eq]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, map_zero]
      refine (Finset.sum_eq_zero fun m _ => ?_).symm
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, CStarMinTensor.tmul, TensorProduct.tmul_zero,
        map_zero]
  · intro x _ hx
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hx), CStarMinTensor.tmul,
      TensorProduct.zero_tmul, map_zero]

/-- The direct sum of a finite family of corepresentations: the block diagonal matrix, with the
blocks numbered in the order of the family.

See more: standard textbooks -/
def directSum {N : ℕ} (V : Fin N → UnitaryCorep G) : UnitaryCorep G where
  dim := ∑ i, (V i).dim
  mat := (Matrix.blockDiagonal' fun i => (V i).mat).reindex finSigmaFinEquiv finSigmaFinEquiv
  corep := ⟨reindex_blockDiagonal'_mem_unitary _ fun i => (V i).corep.mem_unitary, comul_blockDiagonal V⟩

/-- A corepresentation is irreducible when it is nonzero and the only complex matrices commuting
with it are the multiples of the identity.

See more: bdv-ergodic-coactions-with p.6
Convention: the zero-dimensional corepresentation is not irreducible. -/
def IsIrreducible (V : UnitaryCorep G) : Prop :=
  V.dim ≠ 0 ∧ ∀ f : V ⟶ V, ∃ c : ℂ, f = c • 𝟙 V

/-- The categorical and coefficient criteria for irreducibility agree. -/
theorem isIrreducible_iff (V : UnitaryCorep G) :
    V.IsIrreducible ↔ CompactMatrixQuantumGroup.IsIrreducibleMatrix V.mat := by
  refine and_congr Nat.pos_iff_ne_zero.symm ⟨fun h T hT => ?_, fun h f => ?_⟩
  · obtain ⟨c, hc⟩ := h (homMk T hT)
    exact ⟨c, congrArg Hom.matrix hc⟩
  · obtain ⟨c, hc⟩ := h (Hom.matrix f) f.2
    exact ⟨c, hom_ext hc⟩

end UnitaryCorep

namespace CompactMatrixQuantumGroup

variable {m : ℕ}

/-- Two compact matrix quantum groups are monoidally equivalent when their categories of
finite-dimensional unitary corepresentations are equivalent as C*-tensor categories: by a
`ℂ`-linear functor that preserves adjoints, with unitary tensor structure isomorphisms.

See more: bdv-ergodic-coactions-with p.10
Convention: the source's bijection of irreducibles with linear bijections of intertwiner spaces is given in its equivalent categorical form, as every finite-dimensional corepresentation is a sum of irreducible ones; it is stated for compact matrix quantum groups. -/
def IsMonoidallyEquivalent (G : CompactMatrixQuantumGroup.{u} n)
    (H : CompactMatrixQuantumGroup.{u} m) : Prop :=
  ∃ (F : UnitaryCorep G ⥤ UnitaryCorep H) (_ : F.Monoidal) (_ : F.Additive),
    F.Linear ℂ ∧ F.IsEquivalence ∧ Unitary.IsUnitary F

end CompactMatrixQuantumGroup
