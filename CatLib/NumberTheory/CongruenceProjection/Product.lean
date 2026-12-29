/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:38:26 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection

/-! # The congruence group over a product

The product decomposition for matrices of determinant one and for their
diagonal parameters. We use it to split the two-primary factor in
Palcoux, *Grothendieck rings of rank 5*, §5.2 (p. 8).
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups
open Matrix.SpecialLinearGroup
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

/-- The corresponding decomposition of the diagonal torus. -/
def prodUnits (e : R ≃+* A × B) : Rˣ ≃* Aˣ × Bˣ :=
  (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits

/-- The pair of reduction maps of a determinant-one matrix. -/
def projectPair (e : R ≃+* A × B) : SL(2,R) →* SL(2,A) × SL(2,B) :=
  (map ((RingHom.fst A B).comp e.toRingHom)).prod (map ((RingHom.snd A B).comp e.toRingHom))

theorem pair_entry (e : R ≃+* A × B) (M : SL(2,R)) (i j : Fin 2) :
    ((projectPair e M).1.val i j, (projectPair e M).2.val i j) = e (M.val i j) := rfl

/-- Determinant-one matrices on a product of coefficient rings. -/
def prodSL (e : R ≃+* A × B) : SL(2,R) ≃* SL(2,A) × SL(2,B) :=
  MulEquiv.ofBijective (projectPair e) (by
    constructor
    · intro x y h
      apply Subtype.ext
      ext i j
      apply e.injective
      rw [← pair_entry, ← pair_entry, h]
    · rintro ⟨x,y⟩
      let m : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => e.symm (x.val i j, y.val i j)
      have det : m.det = 1 := by
        apply e.injective
        rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one]
        simp only [m, Matrix.of_apply, RingEquiv.apply_symm_apply]
        apply Prod.ext
        · simpa only [Prod.fst_sub, Prod.fst_mul, Prod.fst_one, Matrix.det_fin_two] using x.prop
        · simpa only [Prod.snd_sub, Prod.snd_mul, Prod.snd_one, Matrix.det_fin_two] using y.prop
      let z : SL(2,R) := ⟨m, det⟩
      have h (i j : Fin 2) : ((projectPair e z).1.val i j, (projectPair e z).2.val i j) =
          (x.val i j, y.val i j) :=
        (pair_entry e z i j).trans (e.apply_symm_apply _)
      exact ⟨z, Prod.ext (Subtype.ext (Matrix.ext fun i j => congrArg Prod.fst (h i j)))
        (Subtype.ext (Matrix.ext fun i j => congrArg Prod.snd (h i j)))⟩)

private theorem map_upper (f : R →+* A) (t : R) : map f (upper t) = upper (f t) := by
  apply Subtype.ext
  rw [map_apply_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [upper]

private theorem map_inversion (f : R →+* A) : map f (inversion R) = inversion A := by
  apply Subtype.ext
  rw [map_apply_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [inversion]

private theorem map_diagonal (f : R →+* A) (u : Rˣ) :
    map f (diagonal u) = diagonal (Units.map f u) := by
  apply Subtype.ext
  rw [map_apply_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal]

theorem prodSL_upper (e : R ≃+* A × B) (t : R) :
    prodSL e (upper t) = (upper (e t).1, upper (e t).2) :=
  Prod.ext (map_upper ((RingHom.fst A B).comp e.toRingHom) t)
    (map_upper ((RingHom.snd A B).comp e.toRingHom) t)

theorem prodSL_inversion (e : R ≃+* A × B) :
    prodSL e (inversion R) = (inversion A, inversion B) :=
  Prod.ext (map_inversion ((RingHom.fst A B).comp e.toRingHom))
    (map_inversion ((RingHom.snd A B).comp e.toRingHom))

theorem prodSL_diagonal (e : R ≃+* A × B) (u : Rˣ) :
    prodSL e (diagonal u) = (diagonal (prodUnits e u).1, diagonal (prodUnits e u).2) :=
  Prod.ext (map_diagonal ((RingHom.fst A B).comp e.toRingHom) u)
    (map_diagonal ((RingHom.snd A B).comp e.toRingHom) u)

theorem upper_zero : upper (0:R) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem diagonal_one : diagonal (1:Rˣ) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal]

end CatLib.CongruenceProjection
