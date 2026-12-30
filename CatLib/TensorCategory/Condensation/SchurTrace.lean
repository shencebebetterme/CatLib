/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:17:04 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurBalance
public import CatLib.LinearAlgebra.TraceCoordinates

/-! # Faithful positive traces on both algebras

The ordinary multiplication has the Frobenius closure as trace.
Convolution has the vector functional at the algebra unit as trace,
with positivity detected by the same closure.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [UnitaryMonoidalCategory C] {A : C} [MonObj A] (s : ScalarUnit C)
  (frob : IsBimoduleComultiplication (dagger μ[A])) (h : Commuting A) (n : η[A] ≠ 0)

def dualTrace (s : ScalarUnit C) (frob : IsBimoduleComultiplication (dagger μ[A])) :
    Dual frob →ₗ[ℂ] ℂ := (dirac s A).comp (fourier frob).symm.toLinearMap

theorem dualTrace_fourier (x : A ⟶ A) : dualTrace s frob (fourier frob x) = dirac s A x := rfl

theorem reflect_unit : reflect frob (convolutionUnit A) = convolutionUnit A := by
  apply (fourier frob).injective
  rw [← fourier_star,fourier_unit,star_one]

theorem dirac_reflect (x : A ⟶ A) : dirac s A (reflect frob x) = star (dirac s A x) := by
  have e := plancherel_left s frob x (convolutionUnit A)
  rw [reflect_unit,convolution_unit,unit_dagger] at e
  conv_lhs => arg 2; rw [← unit_convolution (reflect frob x)]
  rw [plancherel_left,e,← haar_dagger,DaggerCategory.dagger_comp,unit_dagger]

include frob h n
theorem dualTrace_positive : IsPositiveTrace (dualTrace s frob) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    exact dirac_cyclic s frob n h ((fourier frob).symm x) ((fourier frob).symm y)
  · intro x
    exact dirac_reflect s frob ((fourier frob).symm x)
  intro x nx
  obtain ⟨y,rfl⟩ := (fourier frob).surjective x
  have ny : y ≠ 0 := fun e => nx (by rw [e,map_zero])
  rw [fourier_star,← fourier_mul,dualTrace_fourier,plancherel_left,h]
  obtain ⟨p,q⟩ := Complex.pos_iff.mp (haar_positive s frob (connected_of_commuting s h n) n ny)
  exact ⟨_,p,Complex.ext rfl q.symm⟩

omit frob n in
theorem haar_trace_of_positive (pos : ∀ x : A ⟶ A, x ≠ 0 → 0 < haar s A (x ≫ dagger x)) : letI := endAlgebra A
    IsPositiveTrace ((haar s A).comp (End.linearEquiv (R := ℂ)).toLinearMap) := by
  let := endAlgebra A
  refine ⟨?_,?_,?_⟩
  · intro x y
    exact congrArg (haar s A) (h y.asHom x.asHom)
  · intro x
    exact haar_dagger s x.asHom
  intro x nx
  have e : x.asHom ≠ 0 := fun z => nx (End.ext z)
  obtain ⟨p,q⟩ := Complex.pos_iff.mp (pos x.asHom e)
  refine ⟨_,p,?_⟩
  change haar s A (dagger x.asHom ≫ x.asHom) = _
  rw [h]
  exact Complex.ext rfl q.symm

theorem haar_trace : letI := endAlgebra A
    IsPositiveTrace ((haar s A).comp (End.linearEquiv (R := ℂ)).toLinearMap) :=
  haar_trace_of_positive s h (fun _ hx => haar_positive s frob (connected_of_commuting s h n) n hx)

end CatLib.QuantumSchur
