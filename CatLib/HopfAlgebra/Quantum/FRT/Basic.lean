/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Comatrix.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Faddeev–Reshetikhin–Takhtajan bialgebras

Given any matrix on the tensor square, impose the relation
`R T₁ T₂ = T₂ T₁ R` on the coefficient matrix `T`. This relation is
stable under products of commuting matrices, giving a unique
bialgebra structure in which `T` is a comatrix.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open Matrix Hopf

universe u v
namespace CatLib.FRT

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The relation `R X₁ X₂ = X₂ X₁ R`, entry by entry. -/
def IsRTT (R : Matrix (ι × ι) (ι × ι) k) {B : Type v} [Semiring B] [Algebra k B]
    (X : Matrix ι ι B) : Prop :=
  ∀ i j m n : ι, ∑ a, ∑ b, R (i, j) (a, b) • (X a m * X b n) =
    ∑ a, ∑ b, R (a, b) (m, n) • (X j b * X i a)

/-- The algebra `A` with the matrix `T` is universal for the relation `R T₁ T₂ = T₂ T₁ R` among
algebras in the universe of `k`. -/
structure IsUniversal (R : Matrix (ι × ι) (ι × ι) k) {A : Type u} [Ring A] [Algebra k A]
    (T : Matrix ι ι A) : Prop where
  rel : IsRTT R T
  exists_hom : ∀ {B : Type u} [Ring B] [Algebra k B] (X : Matrix ι ι B), IsRTT R X →
    ∃ f : A →ₐ[k] B, ∀ i j, f (T i j) = X i j
  adjoin_eq_top : Algebra.adjoin k (Set.range fun p : ι × ι => T p.1 p.2) = ⊤

variable {R : Matrix (ι × ι) (ι × ι) k}

omit [DecidableEq ι] in
/-- Two homomorphisms out of a universal algebra agree when they agree on the entries of `T`. -/
theorem IsUniversal.hom_ext {A : Type u} [Ring A] [Algebra k A] {T : Matrix ι ι A}
    (h : IsUniversal R T) {B : Type v} [Semiring B] [Algebra k B] {f g : A →ₐ[k] B}
    (hfg : ∀ i j, f (T i j) = g (T i j)) : f = g :=
  AlgHom.ext_of_adjoin_eq_top h.adjoin_eq_top (by rintro _ ⟨p, rfl⟩; exact hfg p.1 p.2)

section Relation

variable {B : Type v} [Semiring B] [Algebra k B]

omit [DecidableEq ι] in
/-- An algebra homomorphism keeps the relation. -/
theorem IsRTT.map {C : Type*} [Semiring C] [Algebra k C] {X : Matrix ι ι B} (h : IsRTT R X)
    (f : B →ₐ[k] C) : IsRTT R (X.map f) := by
  intro i j m n
  simpa only [map_sum, map_smul, map_mul, Matrix.map_apply] using congrArg f (h i j m n)

/-- The matrix of the products `X b n * X a m`. -/
private def opProd (X : Matrix ι ι B) : Matrix (ι × ι) (ι × ι) B :=
  of fun p q => X p.2 q.2 * X p.1 q.1

omit [DecidableEq ι] in
/-- The relation in the form of an equation between products of matrices. -/
private theorem isRTT_iff (X : Matrix ι ι B) :
    IsRTT R X ↔ R.map (algebraMap k B) * comatrixProd X X = opProd X * R.map (algebraMap k B) := by
  constructor
  · intro h
    ext ⟨i, j⟩ ⟨m, n⟩
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, comatrixProd_apply, opProd, Algebra.smul_def,
      ← Algebra.commutes] using h i j m n
  · intro h i j m n
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, comatrixProd_apply, opProd, Algebra.smul_def,
      ← Algebra.commutes] using congrFun (congrFun h (i, j)) (m, n)

omit [DecidableEq ι] in
/-- The product of two solutions with commuting entries is a solution. -/
theorem IsRTT.mul {X Y : Matrix ι ι B} (hX : IsRTT R X) (hY : IsRTT R Y)
    (hXY : ∀ a b c d, Commute (X a b) (Y c d)) : IsRTT R (X * Y) := by
  rw [isRTT_iff] at hX hY ⊢
  have h1 : comatrixProd (X * Y) (X * Y) = comatrixProd X X * comatrixProd Y Y := by
    ext p q
    simp only [comatrixProd_apply, Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      (hXY _ _ _ _).symm.mul_mul_mul_comm _ _
  have h2 : opProd (X * Y) = opProd X * opProd Y := by
    ext p q
    simp only [opProd, of_apply, Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      (hXY _ _ _ _).symm.mul_mul_mul_comm _ _
  rw [h1, ← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, ← Matrix.mul_assoc, h2]

/-- The identity matrix is a solution. -/
theorem isRTT_one : IsRTT R (1 : Matrix ι ι B) := by
  have h1 : comatrixProd (1 : Matrix ι ι B) (1 : Matrix ι ι B) = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [comatrixProd_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have h2 : opProd (1 : Matrix ι ι B) = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [opProd, of_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [isRTT_iff, h1, h2, Matrix.mul_one, Matrix.one_mul]

/-- A two-sided inverse of `R`, with both pairs of indices exchanged, has the same solutions. -/
theorem IsRTT.swap_inverse {S : Matrix (ι × ι) (ι × ι) k} {X : Matrix ι ι B}
    (h : IsRTT R X) (hRS : R * S = 1) (hSR : S * R = 1) :
    IsRTT (Matrix.reindex (Equiv.prodComm ι ι) (Equiv.prodComm ι ι) S) X := by
  rw [isRTT_iff] at h
  have h₁ : S.map (algebraMap k B) * opProd X = comatrixProd X X * S.map (algebraMap k B) := by
    calc S.map (algebraMap k B) * opProd X
        = S.map (algebraMap k B) *
            (opProd X * R.map (algebraMap k B)) * S.map (algebraMap k B) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, hRS,
            Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
      _ = comatrixProd X X * S.map (algebraMap k B) := by
          rw [← h, ← Matrix.mul_assoc, ← Matrix.map_mul, hSR,
            Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  intro i j m n
  have e := congrFun (congrFun h₁ (j, i)) (n, m)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, comatrixProd_apply, opProd, Matrix.map_apply, of_apply,
    ← Algebra.smul_def, ← Algebra.commutes] at e
  simp only [Matrix.reindex_apply, submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk]
  rw [Finset.sum_comm, e, Finset.sum_comm]

end Relation

section Structure

variable {A : Type u} [Ring A] [Algebra k A] {T : Matrix ι ι A}

omit [DecidableEq ι] in
/-- Existence and uniqueness of the comultiplication and the counit of a universal algebra. -/
theorem IsUniversal.existsUnique_comul (h : IsUniversal R T) :
    ∃! Δ : A →ₐ[k] A ⊗[k] A, ∀ i j, Δ (T i j) = ∑ l, T i l ⊗ₜ[k] T l j := by
  have hrel := (h.rel.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)).mul
    (h.rel.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A))
    (fun a b c d => by simp [Commute, SemiconjBy])
  obtain ⟨f, hf⟩ := h.exists_hom _ hrel
  refine ⟨f, fun i j => ?_, fun g hg => h.hom_ext fun i j => ?_⟩
  · simpa [Matrix.mul_apply] using hf i j
  · rw [hg, hf]
    simp [Matrix.mul_apply]

/-- Existence and uniqueness of the counit of a universal algebra. -/
theorem IsUniversal.existsUnique_counit (h : IsUniversal R T) :
    ∃! ε : A →ₐ[k] k, ∀ i j, ε (T i j) = if i = j then 1 else 0 := by
  obtain ⟨f, hf⟩ := h.exists_hom (1 : Matrix ι ι k) isRTT_one
  exact ⟨f, fun i j => by simpa [Matrix.one_apply] using hf i j,
    fun g hg => h.hom_ext fun i j => by simp [hg, hf, Matrix.one_apply]⟩

/-- Homomorphisms with the matrix values on `T` satisfy the coalgebra axioms. -/
theorem IsUniversal.coalgebra_axioms (h : IsUniversal R T) (Δ : A →ₐ[k] A ⊗[k] A) (ε : A →ₐ[k] k)
    (hΔ : ∀ i j, Δ (T i j) = ∑ l, T i l ⊗ₜ[k] T l j)
    (hε : ∀ i j, ε (T i j) = if i = j then 1 else 0) :
    (Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (AlgHom.id k A)).comp Δ) =
      (Algebra.TensorProduct.map (AlgHom.id k A) Δ).comp Δ ∧
    (Algebra.TensorProduct.map ε (AlgHom.id k A)).comp Δ =
      (Algebra.TensorProduct.lid k A).symm ∧
    (Algebra.TensorProduct.map (AlgHom.id k A) ε).comp Δ =
      (Algebra.TensorProduct.rid k k A).symm := by
  refine ⟨h.hom_ext fun i j => ?_, h.hom_ext fun i j => ?_, h.hom_ext fun i j => ?_⟩
  · simp only [AlgHom.comp_apply, hΔ, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    exact Finset.sum_comm
  · simp [hΔ, hε, TensorProduct.ite_tmul]
  · simp [hΔ, hε, TensorProduct.tmul_ite]

end Structure

end CatLib.FRT
namespace CatLib
open FRT

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι]

/-- The defining relations on the free algebra: `a = b` is an entry of `R T₁ T₂ = T₂ T₁ R` for
the matrix `T` of free generators. -/
def FRTAlgebra.Rel (R : Matrix (ι × ι) (ι × ι) k) (x y : FreeAlgebra k (ι × ι)) : Prop :=
  ∃ i j m l : ι,
    x = ∑ a, ∑ b, R (i, j) (a, b) • (FreeAlgebra.ι k (a, m) * FreeAlgebra.ι k (b, l)) ∧
    y = ∑ a, ∑ b, R (a, b) (m, l) • (FreeAlgebra.ι k (j, b) * FreeAlgebra.ι k (i, a))

/-- The FRT algebra on generators `t i j`, modulo the RTT relations. -/
def FRTAlgebra (R : Matrix (ι × ι) (ι × ι) k) : Type u :=
  RingQuot (FRTAlgebra.Rel R)
deriving Ring, Algebra k

namespace FRTAlgebra

variable (R : Matrix (ι × ι) (ι × ι) k)

/-- The quotient map from the free algebra. -/
def mk : FreeAlgebra k (ι × ι) →ₐ[k] FRTAlgebra R :=
  RingQuot.mkAlgHom k (Rel R)

/-- The matrix of generating coefficients. -/
def gen : Matrix ι ι (FRTAlgebra R) :=
  Matrix.of fun i j => mk R (FreeAlgebra.ι k (i, j))

theorem mk_surjective : Function.Surjective (mk R) :=
  RingQuot.mkAlgHom_surjective k _

theorem isRTT_gen : IsRTT R (gen R) := fun i j m l => by
  have h : mk R (∑ a, ∑ b, R (i, j) (a, b) • (FreeAlgebra.ι k (a, m) * FreeAlgebra.ι k (b, l))) =
      mk R (∑ a, ∑ b, R (a, b) (m, l) • (FreeAlgebra.ι k (j, b) * FreeAlgebra.ι k (i, a))) :=
    RingQuot.mkAlgHom_rel k ⟨i, j, m, l, rfl, rfl⟩
  simpa only [map_sum, map_smul, map_mul, gen, Matrix.of_apply] using h

variable {R} {B : Type v} [Semiring B] [Algebra k B]

/-- The homomorphism given by a matrix that satisfies the relations. -/
def lift (X : Matrix ι ι B) (hX : IsRTT R X) : FRTAlgebra R →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun p => X p.1 p.2, by
    rintro _ _ ⟨i, j, m, l, rfl, rfl⟩
    simpa only [map_sum, map_smul, map_mul, FreeAlgebra.lift_ι_apply] using hX i j m l⟩

theorem lift_gen (X : Matrix ι ι B) (hX : IsRTT R X) (i j : ι) : lift X hX (gen R i j) = X i j := by
  show RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k (Rel R) _) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem adjoin_range_gen :
    Algebra.adjoin k (Set.range fun p : ι × ι => gen R p.1 p.2) = ⊤ := by
  rw [show (Set.range fun p : ι × ι => gen R p.1 p.2) = mk R '' Set.range (FreeAlgebra.ι k) by
      rw [← Set.range_comp]; rfl,
    Algebra.adjoin_image, FreeAlgebra.adjoin_range_ι, Algebra.map_top, AlgHom.range_eq_top]
  exact mk_surjective R

theorem isUniversal [DecidableEq ι] : IsUniversal R (gen R) where
  rel := isRTT_gen R
  exists_hom X hX := ⟨lift X hX, lift_gen X hX⟩
  adjoin_eq_top := adjoin_range_gen


variable [DecidableEq ι]

/-- A unique coproduct and counit on the FRT algebra make the generators
a comatrix. This works for every matrix, including the matrix of any
endomorphism of a tensor square, without a Yang–Baxter hypothesis. -/
theorem existsUnique_comul_counit (R : Matrix (ι × ι) (ι × ι) k) :
    (∃! Δ : FRTAlgebra R →ₐ[k] FRTAlgebra R ⊗[k] FRTAlgebra R,
      ∀ i j, Δ (gen R i j) = ∑ l, gen R i l ⊗ₜ[k] gen R l j) ∧
    (∃! ε : FRTAlgebra R →ₐ[k] k, ∀ i j, ε (gen R i j) = if i = j then 1 else 0) :=
  ⟨isUniversal.existsUnique_comul, isUniversal.existsUnique_counit⟩

instance instBialgebra (R : Matrix (ι × ι) (ι × ι) k) : Bialgebra k (FRTAlgebra R) :=
  let hΔ := (existsUnique_comul_counit R).1.exists
  let hε := (existsUnique_comul_counit R).2.exists
  let h := isUniversal.coalgebra_axioms _ _ hΔ.choose_spec hε.choose_spec
  Bialgebra.ofAlgHom hΔ.choose hε.choose h.1 h.2.1 h.2.2

theorem isComatrix_gen (R : Matrix (ι × ι) (ι × ι) k) : IsComatrix k (gen R) :=
  ⟨(existsUnique_comul_counit R).1.exists.choose_spec,
    (existsUnique_comul_counit R).2.exists.choose_spec⟩

end FRTAlgebra
end CatLib
