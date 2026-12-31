/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:55:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.WordCoordinates

/-! # Polynomial identities for word coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}

abbrev MRep (G D R : Type) [Group G] [Fintype D] [DecidableEq D] [CommRing R] :=
  G →* Matrix D D R

def matrices (A : Representation ℂ G (D → ℂ)) : MRep G D ℂ :=
  LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp A

def linear (B : MRep G D ℂ) : Representation ℂ G (D → ℂ) :=
  LinearMap.toMatrixAlgEquiv'.symm.toMonoidHom.comp B

@[simp] theorem linear_matrices (A : Representation ℂ G (D → ℂ)) : linear (matrices A) = A :=
  MonoidHom.ext fun g => LinearMap.toMatrixAlgEquiv'.symm_apply_apply (A g)

@[simp] theorem matrices_linear (B : MRep G D ℂ) : matrices (linear B) = B :=
  MonoidHom.ext fun g => LinearMap.toMatrixAlgEquiv'.apply_symm_apply (B g)

theorem matrices_apply (g : G) (i j : D) :
    matrices A g i j = A g (Pi.basisFun ℂ D j) i := by
  rw [Pi.basisFun_apply]
  exact LinearMap.toMatrixAlgEquiv'_apply _ _ _

variable {B : MRep G D R}

def scalar (f : R →+* S) (B : MRep G D R) : MRep G D S := f.mapMatrix.toMonoidHom.comp B

theorem scalar_apply (f : R →+* S) (g : G) (i j : D) : scalar f B g i j = f (B g i j) := rfl

theorem scalar_comp (f : R →+* S) (t : S →+* T) (B : MRep G D R) :
    scalar t (scalar f B) = scalar (t.comp f) B := rfl

structure Based (b : D → G) (o : D) (B : MRep G D R) : Prop where
  unit : b o = 1
  action : ∀ i j, B (b i) j o = (1 : Matrix D D R) j i
  expansion : ∀ g, B g = ∑ i, B g i o • B (b i)

theorem single_unit (i j : D) :
    Pi.basisFun ℂ D i j = (1 : Matrix D D ℂ) j i := by
  rw [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]

theorem Framed.based (a : Framed b o A) : Based b o (matrices A) := by
  refine ⟨a.unit, fun i j => by rw [matrices_apply,a.action,single_unit],fun g => ?_⟩
  have e := congrArg (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := D)) (a.expansion g)
  rw [map_sum] at e
  exact e.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul,matrices_apply]; rfl)

theorem based_iff : Based b o (matrices A) ↔ Framed b o A := by
  refine ⟨fun h => ⟨h.unit,fun i => funext fun j => ?_,?_⟩, Framed.based⟩
  · rw [← matrices_apply,h.action,single_unit]
  apply le_antisymm (Submodule.span_mono (range_comp_subset_range _ _))
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  have e : A g = ∑ i, matrices A g i o • A (b i) := by
    apply LinearMap.toMatrixAlgEquiv'.injective
    simp only [map_sum,map_smul]
    exact h.expansion g
  rw [e]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

theorem Based.linear {B : MRep G D ℂ} (h : Based b o B) : Framed b o (linear B) :=
  based_iff.mp (by rw [matrices_linear]; exact h)


theorem map_trace (f : R →+* S) (X : Matrix D D R) :
    f X.trace = (f.mapMatrix X).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,RingHom.mapMatrix_apply,Matrix.map_apply]

theorem map_smul_matrix (f : R →+* S) (x : R) (X : Matrix D D R) :
    f.mapMatrix (x • X) = f x • f.mapMatrix X := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

theorem Based.scalar (a : Based b o B) (f : R →+* S) : Based b o (scalar f B) := by
  refine ⟨a.unit,fun i j => ?_, fun g => ?_⟩
  · rw [scalar_apply,a.action,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  have e := congrArg f.mapMatrix (a.expansion g)
  simp only [map_sum,map_smul_matrix] at e
  exact e

def gram (b : D → G) (B : MRep G D R) : Matrix D D R :=
  Matrix.of fun i j => (B (b i * b j)).trace

theorem map_gram (f : R →+* S) : f.mapMatrix (gram b B) = gram b (scalar f B) :=
  Matrix.ext fun i j => map_trace f (B (b i * b j))

theorem trace_matrices (g : G) :
    (matrices A g).trace = LinearMap.trace ℂ (D → ℂ) (A g) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ D), LinearMap.toMatrix_eq_toMatrix']
  rfl

theorem Framed.gram_unit (h : Framed b o A) :
    IsUnit (gram b (matrices A)).det ↔ A.IsSemisimpleRepresentation := by
  have e : (gram b (matrices A)).col = testRows A b ∘ (A ∘ b) := by
    funext i j
    change (matrices A (b j * b i)).trace = _
    rw [trace_matrices,map_mul]
    rfl
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_col_iff_isUnit,
    e,trace_test h.span h.independent]
end CatLib.Frobenius.Deformation
