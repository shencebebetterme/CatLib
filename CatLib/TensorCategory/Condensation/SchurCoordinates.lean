/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:17:56 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurTrace
public import CatLib.FusionRing.Analysis.FourierPair

/-! # Coordinates of the commutative side and its Jones atom

The convolution identity is the outer product of the unit vector.
It is supported at one atom, with coefficient the squared length of
that vector. No choice of normalization is made here.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]

structure Coordinates (I : Type*) (A : C) where
  eval : (I → ℂ) ≃ₗ[ℂ] (A ⟶ A)
  mul : ∀ x y, eval (x*y) = eval y ≫ eval x
  map_star : ∀ x, eval (star x) = dagger (eval x)

namespace Coordinates
variable {I : Type*} {A : C} (E : Coordinates I A)

include E in
theorem commuting : Commuting A := by
  intro x y
  obtain ⟨x,rfl⟩ := E.eval.surjective x
  obtain ⟨y,rfl⟩ := E.eval.surjective y
  rw [← E.mul,← E.mul,mul_comm]

theorem one : E.eval 1 = 𝟙 A := by
  obtain ⟨x,h⟩ := E.eval.surjective (𝟙 A)
  have e := E.mul 1 x
  rwa [_root_.one_mul,h,id_comp,eq_comm] at e

theorem positive_iff (f : I → ℂ) : Positive (E.eval f) ↔ 0 ≤ f := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨z,rfl⟩ := E.eval.surjective x
    rw [← E.map_star,← E.mul,E.eval.injective.eq_iff] at h
    rw [h]
    exact fun i => star_mul_self_nonneg (z i)
  intro h
  let z : I → ℂ := fun i => ↑(Real.sqrt (f i).re)
  refine ⟨E.eval z,?_⟩
  rw [← E.map_star,← E.mul,E.eval.injective.eq_iff]
  ext1 i
  obtain ⟨u,v⟩ := Complex.nonneg_iff.mp (h i)
  simp only [Pi.mul_apply,Pi.star_apply,z,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,Real.mul_self_sqrt u]
  exact Complex.ext rfl v.symm

variable [MonoidalCategory C] {A : C} [MonObj A] (s : ScalarUnit C) (E : Coordinates I A)

theorem exists_jones (n : η[A] ≠ 0) :
    ∃ i, E.eval.symm (convolutionUnit A) = mass s A • point i := by
  let v := E.eval.symm (convolutionUnit A)
  have b : E.eval v = convolutionUnit A := E.eval.apply_symm_apply _
  have nv : v ≠ 0 := by
    intro z
    rw [z,map_zero] at b
    have m := dirac_convolutionUnit s A
    rw [← b,map_zero] at m
    exact (mul_ne_zero (mass_pos s n).ne' (mass_pos s n).ne') m.symm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
  have e (f : I → ℂ) : f * v = (dirac s A (E.eval f) / mass s A) • v := by
    apply E.eval.injective
    rw [E.mul,map_smul,b,convolutionUnit,assoc,vector_action s (connected_of_commuting s E.commuting n) n,Linear.comp_smul]
  have p (f : I → ℂ) : f i = dirac s A (E.eval f) / mass s A :=
    mul_right_cancel₀ hi (congrFun (e f) i)
  have r := p v
  rw [b,dirac_convolutionUnit,mul_div_cancel_right₀ _ (mass_pos s n).ne'] at r
  refine ⟨i,?_⟩
  have k := e (point i)
  rw [← p,point_self,one_smul,mul_comm,point_mul,r] at k
  exact k.symm

end Coordinates

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [UnitaryMonoidalCategory C] {A : C} [MonObj A]

theorem exists_coordinates_of_positive [FiniteDimensional ℂ (A ⟶ A)] (s : ScalarUnit C)
    (h : Commuting A) (pos : ∀ x : A ⟶ A, x ≠ 0 → 0 < haar s A (x ≫ dagger x)) :
    ∃ r : ℕ, Nonempty (Coordinates (Fin r) A) := by
  let := endAlgebra A
  let : FiniteDimensional ℂ (End A) := Module.Finite.of_surjective
    (End.linearEquiv (R := ℂ) (X := A)).symm.toLinearMap (LinearEquiv.surjective _)
  obtain ⟨r,⟨F⟩⟩ := (haar_trace_of_positive s h pos).exists_starAlgEquiv_fun
    (fun x y => End.ext (h y.asHom x.asHom))
  exact ⟨r,⟨⟨F.toAlgEquiv.toLinearEquiv.trans End.linearEquiv,
    fun x y => congrArg End.asHom (map_mul F x y),fun x => congrArg End.asHom (map_star F x)⟩⟩⟩

theorem exists_coordinates [FiniteDimensional ℂ (A ⟶ A)] (s : ScalarUnit C)
    (frob : IsBimoduleComultiplication (dagger μ[A])) (h : Commuting A) (n : η[A] ≠ 0) :
    ∃ r : ℕ, Nonempty (Coordinates (Fin r) A) :=
  exists_coordinates_of_positive s h (fun _ hx => haar_positive s frob (connected_of_commuting s h n) n hx)

end CatLib.QuantumSchur
