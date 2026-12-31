/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:33:57 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.SimpleDegrees
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-! # Simple degrees and full matrix quotients

We will carry matrix units and their preimages along with the Hopf
structure constants. Having a matrix quotient survives arbitrary
extension of scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000

section
variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ}

def MatrixQuotient (k A : Type*) [CommRing k] [Ring A] [Algebra k A] (n : ℕ) : Prop :=
  ∃ q : A →ₐ[k] Matrix (Fin n) (Fin n) k, Surjective q

theorem quotient_of_units (q : A →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : ∀ i j, ∃ a, q a = Matrix.single i j 1) : Surjective q := by
  intro M
  induction M using Matrix.induction_on' with
  | h_zero => exact ⟨0,map_zero q⟩
  | h_add X Y x y =>
    obtain ⟨a,rfl⟩ := x
    obtain ⟨b,rfl⟩ := y
    exact ⟨_,map_add q a b⟩
  | h_std_basis i j c =>
    obtain ⟨a,t⟩ := h i j
    exact ⟨c • a,by rw [map_smul,t,Matrix.smul_single,smul_eq_mul,mul_one]⟩

theorem MatrixQuotient.baseChange (s : MatrixQuotient k A n) (K : Type*) [Field K]
    [Algebra k K] : MatrixQuotient K (K ⊗[k] A) n := by
  obtain ⟨q,h⟩ := s
  let v : A →ₐ[k] Matrix (Fin n) (Fin n) K := (Algebra.ofId k K).mapMatrix.comp q
  let g := Algebra.TensorProduct.lift (Algebra.ofId K _) v (fun x y => Algebra.commutes x (v y))
  refine ⟨g,quotient_of_units g ?_⟩
  intro i j
  obtain ⟨a,t⟩ := h (Matrix.single i j 1)
  exact ⟨1 ⊗ₜ[k] a,by
    unfold g v
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul,AlgHom.comp_apply,t,
      AlgHom.mapMatrix_apply,Matrix.map_single,map_one]⟩

end

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}

theorem MatrixQuotient.of_simple [IsAlgClosed k] [FiniteDimensional k A]
    (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    (h : IsSimpleModule A V) : 0 < finrank k V ∧ MatrixQuotient k A (finrank k V) := by
  obtain ⟨nt,cyclic⟩ := isSimpleModule_iff_toSpanSingleton_surjective.mp h
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let := Module.Finite.of_surjective (LinearMap.toSpanSingleton A V v) (cyclic v hv)
  let : FiniteDimensional k V := Module.Finite.trans A V
  let b := Module.finBasis k V
  let ρ : A →ₐ[k] End k V := Algebra.lsmul k k V
  refine ⟨finrank_pos, (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ,?_⟩
  apply (LinearMap.toMatrixAlgEquiv b).surjective.comp
  intro f
  let f' : End (End A V) V :=
    { toFun := f
      map_add' := map_add f
      map_smul' := by
        intro a x
        obtain ⟨c,rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 a
        exact map_smul f c x }
  have := Module.Finite.of_restrictScalars_finite k (End A V) V
  obtain ⟨a,ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective f'
  exact ⟨a,LinearMap.ext fun x => LinearMap.congr_fun ha x⟩

theorem MatrixQuotient.degree (s : MatrixQuotient k A n) (hn : 0 < n) :
    ∃ X : FiniteModuleRep k A, CategoryTheory.Simple X ∧ n = finrank k X.V := by
  obtain ⟨q,h⟩ := s
  let e := LinearMap.toMatrixAlgEquiv (Pi.basisFun k (Fin n))
  let X : FiniteModuleRep k A :=
    { V := ModuleCat.of k (Fin n → k), ρ := e.symm.toAlgHom.comp q }
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nontrivial X.V := inferInstanceAs (Nontrivial (Fin n → k))
  refine ⟨X,FiniteModuleRep.simple_of_orbits X ?_,?_⟩
  · intro x hx y
    obtain ⟨l,t⟩ := Module.Projective.exists_dual_eq_one k hx
    obtain ⟨a,v⟩ := h (e (l.smulRight y))
    exact ⟨a,by
      change e.symm (q a) x = y
      rw [v,e.symm_apply_apply,LinearMap.smulRight_apply,t,one_smul]⟩
  change n = finrank k (Fin n → k)
  rw [Module.finrank_pi,Fintype.card_fin]

end CatLib.ScalarDescent
