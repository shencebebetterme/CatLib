/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:55:12 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LatticeDatum
public import CatLib.HopfAlgebra.Quantum.Bialgebra

/-! # Bialgebra structure for a quantum group with extended torus

Extend the coproduct and counit from the root algebra by sending every
toral element to a group-like element. -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.LatticeDatum
open TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι Λ : Type*} [Field k] [AddCommGroup Λ] {D : Datum k ι} (L : LatticeDatum D Λ)

/-- Send the extended torus diagonally and use the existing coproduct on
the root algebra. -/
def comul : L.AlgebraOf →ₐ[k] L.AlgebraOf ⊗[k] L.AlgebraOf :=
  L.lift ((Algebra.TensorProduct.map L.ofRoot L.ofRoot).comp (coproduct D))
    (fun μ => L.toral μ ⊗ₜ[k] L.toral μ) {
      zero := by rw [toral_zero, Algebra.TensorProduct.one_def]
      add := fun μ ν => by rw [toral_add, Algebra.TensorProduct.tmul_mul_tmul]
      root := fun i => by
        rw [K, AlgHom.comp_apply, coproduct_gen, delta, Algebra.TensorProduct.map_tmul,
          ofRoot_K]
      pos := fun μ i => by
        rw [AlgHom.comp_apply, E, coproduct_gen, delta]
        simp only [map_add, map_one,
          Algebra.TensorProduct.map_tmul, ofRoot_K, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, toral_mul_E,
          toral_comm L μ (L.root i), smul_tmul', tmul_smul, smul_add]
      neg := fun μ i => by
        rw [AlgHom.comp_apply, F, coproduct_gen, delta]
        simp only [map_add, map_one,
          Algebra.TensorProduct.map_tmul, ofRoot_Kinv, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, toral_mul_F,
          toral_comm L μ (-L.root i), smul_tmul', tmul_smul, smul_add] }

/-- Every toral element has counit one. -/
def counit : L.AlgebraOf →ₐ[k] k :=
  L.lift (augmentation D) (fun _ => 1) (by
    constructor <;> intros <;> simp [E, F, K, epsilon])

@[simp] theorem comul_toral (μ : Λ) : L.comul (L.toral μ) = L.toral μ ⊗ₜ[k] L.toral μ :=
  L.lift_toral _ _ _ _

@[simp] theorem counit_toral (μ : Λ) : L.counit (L.toral μ) = 1 :=
  L.lift_toral _ _ _ _

@[simp] theorem comul_ofRoot (a : Generator ι) :
    L.comul (L.ofRoot (gen D a)) = Algebra.TensorProduct.map L.ofRoot L.ofRoot (delta D a) := by
  rw [comul, lift_ofRoot, AlgHom.comp_apply, coproduct_gen]

@[simp] theorem counit_ofRoot (a : Generator ι) :
    L.counit (L.ofRoot (gen D a)) = epsilon k a := by
  rw [counit, lift_ofRoot, augmentation_gen]

instance bialgebra : Bialgebra k L.AlgebraOf := by
  refine Bialgebra.ofAlgHom L.comul L.counit ?_ ?_ ?_
  · apply L.hom_ext (S := L.AlgebraOf ⊗[k] (L.AlgebraOf ⊗[k] L.AlgebraOf))
    · intro a
      cases a <;> simp only [AlgHom.comp_apply, comul_ofRoot, delta, map_add,
        Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, Algebra.TensorProduct.one_def,
        add_tmul, tmul_add] <;> rfl
    · intro μ
      simp only [AlgHom.comp_apply, comul_toral, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rfl
  · apply L.hom_ext
    · intro a
      cases a <;> simp only [AlgHom.comp_apply, comul_ofRoot, delta, map_add,
        Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, counit_ofRoot, epsilon,
        zero_tmul, zero_add] <;> rfl
    · intro μ
      simp only [AlgHom.comp_apply, comul_toral, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        counit_toral]
      rfl
  · apply L.hom_ext (S := L.AlgebraOf ⊗[k] k)
    · intro a
      cases a <;> simp only [AlgHom.comp_apply, comul_ofRoot, delta, map_add,
        Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, counit_ofRoot, epsilon,
        tmul_zero, add_zero] <;> rfl
    · intro μ
      simp only [AlgHom.comp_apply, comul_toral, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        counit_toral]
      rfl

theorem isGroupLike_toral (μ : Λ) : IsGroupLikeElem k (L.toral μ) :=
  ⟨L.counit_toral μ, L.comul_toral μ⟩

theorem isSkewPrimitive_E (i : ι) :
    Coalgebra.IsSkewPrimitiveElem k 1 (L.toral (L.root i)) (L.ofRoot (E D i)) := by
  refine ⟨L.counit_ofRoot (.E i), ?_⟩
  apply (L.comul_ofRoot (.E i)).trans
  rw [delta, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    map_one, ofRoot_K, add_comm]

theorem isSkewPrimitive_F (i : ι) :
    Coalgebra.IsSkewPrimitiveElem k (L.toral (-L.root i)) 1 (L.ofRoot (F D i)) := by
  refine ⟨L.counit_ofRoot (.F i), ?_⟩
  apply (L.comul_ofRoot (.F i)).trans
  rw [delta, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    map_one, ofRoot_Kinv, add_comm]

end CatLib.QuantumGroup.LatticeDatum
