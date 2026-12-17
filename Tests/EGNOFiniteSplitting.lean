/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:54:06 +08:00
-/
import CatLib.FusionCategory.Symmetric.FiniteSplitting

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.SplittingTarget
attribute [local instance] Abelian.hasFiniteBiproducts
universe v u w
variable {k : Type w} [Field k] [CharZero k] {C : SplittingTarget.{v,u} k}
    {A : Type*} [Category* A] [Abelian A] [Linear k A] [MonoidalCategory A]
    [RigidCategory A] [MonoidalPreadditive A] [IsTensorCategory k A]
    [SymmetricCategory A] (J : A ⥤ C.obj) [J.Additive] [J.Braided] [J.Linear k]
    [PreservesFiniteColimits J] {L : C.obj} (line : OddLine L) [HasRightDual L]

include line in
example [IsAlgClosed k] (growth : HasSubexponentialGrowth A)
    {ι τ : Type*} [Finite ι] [Finite τ]
    (S : ι → ShortComplex A) (hs : ∀ i, (S i).ShortExact) (X : τ → A) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D),
      IsTensorFunctor k (J ⋙ e.F) ∧
      (∀ i, Nonempty ((S i).map (J ⋙ e.F)).Splitting) ∧
      ∀ i, ∃ (m : ℕ) (p : Fin m → Bool),
        Nonempty (e.F.obj (J.obj (X i)) ≅ ⨁ fun j => if p j then e.F.obj L else 𝟙_ D.obj) := by
  choose d h using fun i => growth.exists_relation k (X i)
  obtain ⟨D,e,t,r,b⟩ := split_objects_and_sequences (C := C) S hs line X d J h
  refine ⟨D,e,t,r,fun i => ?_⟩
  obtain ⟨m,p,_,iso⟩ := b i
  exact ⟨m,p,iso⟩

#print axioms AlternatingPower.mono_map_point
#print axioms AlternatingPower.map_point_ne_zero
#print axioms TruncatedSymmetric.map_point_symmetric
#print axioms TruncatedSymmetric.create_entry
#print axioms exists_point_algebra
#print axioms mono_dual_point
#print axioms split_free_of_dual_point
#print axioms split_unit_epi
#print axioms splitEpi_of_lift_coevaluation
#print axioms splitEpi_map_of_square
#print axioms split_epi
#print axioms split_epi_finset
#print axioms preservesMonomorphisms_of_rightExactMonoidal_of_tensorRight
#print axioms shortExact_of_rightExactMonoidal_of_tensorRight
#print axioms isTensorFunctor_of_rightExactMonoidal_of_tensorRight
#print axioms SplittingTarget.tensorFunctor
#print axioms split_exact
#print axioms split_objects_and_sequences
#print axioms HasSubexponentialGrowth.exists_relation
