/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:54:13 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurCoordinates
public import CatLib.CategoryTheory.Dagger.OrthogonalSplitting
public import CatLib.TensorCategory.Condensation.UnitaryMultiplication
public import CatLib.TensorCategory.Condensation.FiniteModules

/-! # Strict positivity of convolution with the identity

For a simple regular module the image of left multiplication by a
nonzero map is the whole module. This argument works before choosing a
dagger Frobenius structure.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory MonObj CStarCategory Limits
open UnitaryMonoidalCategory
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [UFC C] {A : C} [MonObj A] [Simple (RightModules.regular A)]

namespace UnitaryMultiplication

theorem left_epi {X : C} {u : X ⟶ A} (hu : u ≠ 0) : Epi (left u) := by
  let f : (rightModuleMonad A).free.obj X ⟶ RightModules.regular A := by
    refine ⟨left u,?_⟩
    change left u ▷ A ≫ μ[A] = ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ left u
    rw [intertwine,assoc]
  have ne : f ≠ 0 := by
    intro he
    have z : left u = 0 := congrArg Monad.Algebra.Hom.f he
    have e := congrArg (X ◁ η[A] ≫ ·) z
    rw [left,whisker_exchange_assoc,MonObj.mul_one,comp_zero,rightUnitor_naturality] at e
    exact hu ((cancel_epi (ρ_ X).hom).mp (e.trans comp_zero.symm))
  let := epi_of_nonzero_to_simple ne
  exact inferInstanceAs (Epi ((rightModuleMonad A).forget.map f))

end UnitaryMultiplication

namespace QuantumSchur
open UnitaryMultiplication

omit [Simple (RightModules.regular A)] in
theorem convolution_left_weighted (b y : A ⟶ A) :
    convolution (b ≫ dagger b) y =
      dagger (left (dagger b)) ≫ A ◁ y ≫ left (dagger b) := by
  simp only [convolution,MonoidalCategory.tensorHom_def,comp_whiskerRight,left,
    DaggerCategory.dagger_comp,dagger_whiskerRight,DaggerCategory.dagger_dagger,
    assoc,whisker_exchange_assoc]

omit [Simple (RightModules.regular A)] in
theorem convolution_left_square (b : A ⟶ A) :
    convolution (b ≫ dagger b) (𝟙 A) = dagger (left (dagger b)) ≫ left (dagger b) := by
  simp [convolution_left_weighted]

/-- The transfer is positivity improving for every strictly positive weight. -/
theorem convolution_strict_of_iso {x y : A ⟶ A} (hx : Positive x) (nx : x ≠ 0)
    (hy : Positive y) [IsIso y] : Mono (convolution x y) := by
  obtain ⟨b,rfl⟩ := hx
  let f := left (dagger b)
  have h : dagger b ≠ 0 := fun e => nx (by rw [e,comp_zero])
  let : Epi f := left_epi h
  let := mono_dagger_of_epi f
  have m : Positive (A ◁ y) := by
    rw [← id_tensorHom]
    exact Positive.tensor ⟨𝟙 A,by simp⟩ hy
  rw [convolution_left_weighted]
  simpa only [DaggerCategory.dagger_dagger] using m.mono_sandwich (dagger f)

theorem convolution_strict {x : A ⟶ A} (hx : Positive x) (nx : x ≠ 0) :
    Mono (convolution x (𝟙 A)) :=
  convolution_strict_of_iso hx nx ⟨𝟙 A,by simp⟩

theorem haar_positive_of_simple (s : ScalarUnit C) (n : η[A] ≠ 0) (b : A ⟶ A) (nb : b ≠ 0) :
    0 < haar s A (b ≫ dagger b) := by
  let f := left (dagger b)
  let : Epi f := left_epi (fun e => nb ((dagger_eq_zero_iff _).mp e))
  have x : η[A] ≫ dagger f ≠ 0 := by
    intro z
    have e := congrArg dagger z
    rw [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,dagger_zero] at e
    exact n ((dagger_eq_zero_iff _).mp ((cancel_epi f).mp (e.trans comp_zero.symm)))
  change 0 < scalar s (η[A] ≫ convolution (b ≫ dagger b) (𝟙 A) ≫ dagger η[A])
  rw [convolution_left_square]
  simpa only [f,DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,assoc] using scalar_square s x

end QuantumSchur
end CatLib
