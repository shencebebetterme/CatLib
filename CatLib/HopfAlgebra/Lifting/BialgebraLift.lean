/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:28:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.CounitIdentities
public import CatLib.HopfAlgebra.Lifting.SpecialFiber

/-! # Lifting the bialgebra on a fixed algebra lift

For a finite free lift of the multiplication, adic completeness and
the two semisimplicity conditions on the special fiber suffice to lift
the bialgebra structure. This is the existence step in Etingof–Gelaki,
Theorem 2.1(i), separated from the construction of the algebra lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe v
variable {R k H : Type*} {A : Type v} [CommRing R] [IsDomain R] [Field k] [Algebra R k]
    [Ring A] [Algebra R A] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    {t : R} [IsAdicComplete (Ideal.span {t}) R]
    {r : Reduction (algebraMap R k) A H}

/-- A lift of the underlying algebra admits a compatible bialgebra structure. -/
theorem bialgebraLift (h : Residue (algebraMap R k) t) (nt : t ≠ 0)
    (hr : ∀ x y, r.f (x*y) = r.f x * r.f y) (one : r.f 1 = 1)
    (co : IsCosemisimpleCoalgebra k H) :
    ∃ (B : Type v) (_ : Ring B) (_ : Bialgebra R B),
      Free R B ∧ Module.Finite R B ∧ Nonempty (k ⊗[R] B ≃ₐc[k] H) := by
  obtain ⟨d,hd,dm,hc⟩ := lift_coproduct hr h nt co
  obtain ⟨e,he,em⟩ := lift_multiplicative hr
    (s := scalars (algebraMap R k)) (fun x y => map_mul (algebraMap R k) x y) h nt (Bialgebra.counitAlgHom k H)
  have d1 : d 1 = 1 := by
    apply unital (s := r.tensor r) h _ dm
    rw [hd,one,Bialgebra.comul_one,Algebra.TensorProduct.one_def,
      Algebra.TensorProduct.one_def,Reduction.tensor_tmul,one]
  have e1 : e 1 = 1 := by
    apply unital (s := scalars (algebraMap R k)) h _ em
    rw [he,one,map_one]
    exact (map_one (algebraMap R k)).symm
  let D := AlgHom.ofLinearMap d d1 dm
  let E := AlgHom.ofLinearMap e e1 em
  obtain ⟨hl,hr'⟩ := counit_identities E D hr h nt he hd hc
  have assoc : (Algebra.TensorProduct.assoc R R R A A A).toAlgHom.comp
      ((Algebra.TensorProduct.map D (AlgHom.id R A)).comp D) =
        (Algebra.TensorProduct.map (AlgHom.id R A) D).comp D := by
    apply AlgHom.ext
    intro x
    change (TensorProduct.assoc R A A A) (d.rTensor A (d x)) = d.lTensor A (d x)
    rw [hc,splitLast,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  have left : (Algebra.TensorProduct.map E (AlgHom.id R A)).comp D =
      (Algebra.TensorProduct.lid R A).symm.toAlgHom := by
    apply AlgHom.ext
    intro x
    exact (Algebra.TensorProduct.lid R A).injective
      ((hl x).trans ((Algebra.TensorProduct.lid R A).apply_symm_apply x).symm)
  have right : (Algebra.TensorProduct.map (AlgHom.id R A) E).comp D =
      (Algebra.TensorProduct.rid R R A).symm.toAlgHom := by
    apply AlgHom.ext
    intro x
    exact (Algebra.TensorProduct.rid R R A).injective
      ((hr' x).trans ((Algebra.TensorProduct.rid R R A).apply_symm_apply x).symm)
  let b := Bialgebra.ofAlgHom D E assoc left right
  exact ⟨A, inferInstance, b, Free.of_basis r.b, Module.Finite.of_basis r.b, specialFiberEquiv h one hr he hd⟩

end CatLib.HopfLifting
