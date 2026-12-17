/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:52:36 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.SimultaneousSplitting
public import CatLib.FusionCategory.Symmetric.SplittingEpi
public import CatLib.TensorCategory.RightExactTensorFunctor
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit
public import CatLib.TensorCategory.SchurGrowth
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-! # Simultaneous splitting of objects and exact sequences

The finite-family part of Deligne, *Catégories tensorielles*, §2.11.
Work in any symmetric closed enlargement admitting the splitting construction.
The extension is faithful and exact on the original tensor category, even
though no flatness is assumed on the whole enlargement.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace SplittingTarget
open TensorPermutation
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type w} [Field k] [CharZero k] {C : SplittingTarget.{v,u} k}
    {A : Type*} [Category* A] [Abelian A] [Linear k A] [MonoidalCategory A]
    [RigidCategory A] [MonoidalPreadditive A] [IsTensorCategory k A]
    (J : A ⥤ C.obj) [J.Additive] [J.Monoidal] [J.Linear k] [PreservesFiniteColimits J]
    {ι : Type*} (S : ι → ShortComplex A) (hs : ∀ i, (S i).ShortExact)

omit [CharZero k] in
/-- Every extension remains a tensor functor on the original rigid category. -/
theorem tensorFunctor : IsTensorFunctor k J := by
  let : Simple (𝟙_ A) := RingCategory.simpleUnit k
  exact isTensorFunctor_of_rightExactMonoidal_of_tensorRight k J C.nonzero

include hs

/-- The image of each sequence is split exact, including the prescribed
inclusion of the first term. -/
theorem split_exact [Finite ι] :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D),
      ∀ i, Nonempty ((S i).map (J ⋙ e.F)).Splitting := by
  let := Fintype.ofFinite ι
  have (i : ι) : Epi (S i).g := (hs i).epi_g
  obtain ⟨D,e,h⟩ := split_epi_finset (C := C) J (fun i => (S i).g) Finset.univ
  refine ⟨D,e,fun i => ?_⟩
  have ex := (tensorFunctor (C := D) (J ⋙ e.F)).exactSeq (S i) (hs i)
  have : IsSplitEpi ((S i).map (J ⋙ e.F)).g := h i (Finset.mem_univ _)
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ ex.exact (section_ _) (IsSplitEpi.id _) ex.mono_f⟩

section
variable [SymmetricCategory A]
    {L : C.obj} (line : OddLine L) [HasRightDual L]
    {ι' : Type*} (X : ι' → A) (d : ι' → ℕ)
include line

/-- Finitely many objects split into super lines while finitely many
specified short exact sequences split. The bound on each number of lines
depends only on its permutation relation. -/
theorem split_objects_and_sequences [Finite ι] [Finite ι']
    (B : A ⥤ C.obj) [B.Additive] [B.Braided] [B.Linear k] [PreservesFiniteColimits B]
    (h : ∀ i, HasRelation k (X i) (d i)) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D),
      IsTensorFunctor k (B ⋙ e.F) ∧
      (∀ i, Nonempty ((S i).map (B ⋙ e.F)).Splitting) ∧
      ∀ i, ∃ (m : ℕ) (parity : Fin m → Bool), m < d i ∧
        Nonempty (e.F.obj (B.obj (X i)) ≅ ⨁ fun j => if parity j then e.F.obj L else 𝟙_ D.obj) := by
  obtain ⟨D,e,t⟩ := split_exact (C := C) B S hs
  let : HasRightDual (e.F.obj L) :=
    { rightDual := e.F.obj (Lᘁ), exact := mapExactPairing e.F L (Lᘁ) }
  let (i : ι') : HasRightDual ((B ⋙ e.F).obj (X i)) :=
    { rightDual := (B ⋙ e.F).obj ((X i)ᘁ),
      exact := mapExactPairing (B ⋙ e.F) (X i) ((X i)ᘁ) }
  obtain ⟨E,f,r⟩ := split_finite (C := D) (line.map e.F) (fun i => (B ⋙ e.F).obj (X i))
    d (fun i => (h i).map (B ⋙ e.F))
  refine ⟨E,e.comp f,tensorFunctor (C := E) _,fun i => ?_,r⟩
  obtain ⟨s⟩ := t i
  exact ⟨s.map f.F⟩

end
end SplittingTarget

open TensorPermutation RectangularTableau
variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] {A : Type*} [Category* A]
    [MonoidalCategory A] [SymmetricCategory A] [Abelian A] [Linear k A] [LocallyFinite k A]

/-- The square Young symmetrizer used in EGNO 9.11.6 supplies the normalized
permutation identity used to split the object. The coefficient at the
identity is unchanged by the enumeration of boxes. -/
theorem HasSubexponentialGrowth.exists_relation (h : HasSubexponentialGrowth A) (X : A) :
    ∃ d, HasRelation k X d := by
  obtain ⟨m,r⟩ := (h.eventually_young_eq_zero k X).exists
  let l := (finProdFinEquiv (m := 2*m) (n := 2*m)).permCongrHom
  let e := MonoidAlgebra.domCongr k k l
  refine ⟨2*m*(2*m), e (young k (2*m) (2*m)), ?_, r ((action k X (Equiv.refl _)).comp e.toAlgHom)⟩
  unfold e
  rw [MonoidAlgebra.coeff_domCongr, map_one, young_coefficient]

end CatLib
