/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:03:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorDefect
public import CatLib.CategoryTheory.Semisimple.NumberedComponents
public import CatLib.Classification.RankFour.FibonacciSquareBraided
public import CatLib.FusionCategory.Fibonacci.TensorComponents
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity
public import CatLib.Models.RankFour.PerronRows

/-!
# Braided autoequivalences of a Fibonacci square

An autoequivalence fixing the two Fibonacci generators is monoidally
isomorphic to the identity. The normalization on each trivalent vertex
determines the two square comparisons. The braiding supplies the mixed
comparison in the other order.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.SquareFactors
open CategoryTheory MonoidalCategory MonoidalComparison RankFour
open scoped goldenRatio Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (P : SquareFactors C)

set_option quotPrecheck false
local notation "A" => (P.index 1).rep
local notation "B" => (P.index 2).rep

theorem dimensions_fp (i : Fin 4) :
    fusionFPDim ℂ (P.index i).rep = ![1,φ,φ,1 + φ] i := by
  rw [← categoryTable_fpDim ℂ P.index,P.table,Model.fibonacci_character.fpDim_eq]
  open QuadraticConductor in
    fin_cases i <;> norm_num [fibonacciDimensions,fibonacciConstant,fibonacciPhi]

include P in
theorem invertible (i : SimpleClass C) (h : IsTensorInvertible i.rep) :
    i = fusionUnitClass ℂ := by
  obtain ⟨j,rfl⟩ := P.index.surjective i
  have dim := fusionFPDim_rep_of_invertible ℂ (P.index j) h
  rw [P.dimensions_fp] at dim
  fin_cases j
  · exact P.unit
  all_goals norm_num at dim; linarith [Real.one_lt_goldenRatio,Real.sqrt_nonneg 5]

theorem generator_split (i : Fin 4) (hi : i = 1 ∨ i = 2) :
    fusionFPDim ℂ (P.index i).rep = φ ∧ Nonempty (Split (P.index i).rep) := by
  have dim : fusionFPDim ℂ (P.index i).rep = φ := by
    rw [P.dimensions_fp]
    rcases hi with rfl|rfl <;> rfl
  let d := (fusionDualClassRepIso ℂ (P.index i)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep (P.dual i))
  obtain ⟨e⟩ := fibonacci_tensor_square ℂ d dim P.invertible
  exact ⟨dim,⟨Split.ofIso e⟩⟩

theorem productIso : Nonempty ((P.index 3).rep ≅ A ⊗ B) := by
  apply Nonempty.map Iso.symm
  apply iso_of_simple_multiplicities ℂ (A ⊗ B) (P.index 3)
  intro i
  obtain ⟨j,rfl⟩ := P.index.surjective i
  change categoryTable ℂ P.index 1 2 j = _
  rw [P.table,Equiv.apply_eq_iff_eq]
  fin_cases j <;> simp <;> decide

def objects : Fin 4 → C := ![𝟙_ C,A,B,A ⊗ B]

theorem rep (x : Fin 4) : Nonempty ((P.index x).rep ≅ P.objects x) := by
  fin_cases x
  · exact ⟨eqToIso (congrArg SimpleClass.rep P.unit) ≪≫ fusionUnitClassRepIso ℂ⟩
  · exact ⟨Iso.refl _⟩
  · exact ⟨Iso.refl _⟩
  · exact P.productIso

variable [BraidedCategory C] {F : C ⥤ C} [F.Braided] [F.Additive] [F.Linear ℂ]

omit [F.Additive] [F.Linear ℂ] in
/-- Every tensor comparison reduces to the two squares and the
comparison in one order on the pair of generators. -/
theorem monoidal_of_generators (e : 𝟭 C ≅ F)
    (u : e.app (𝟙_ C) = Functor.Monoidal.εIso F)
    (aa : At e A A) (bb : At e B B) (ab : At e A B) : e.hom.IsMonoidal := by
  obtain ⟨_,⟨S⟩⟩ := P.generator_split 1 (.inl rfl)
  obtain ⟨_,⟨T⟩⟩ := P.generator_split 2 (.inr rfl)
  have ba := ab.flip
  have ac : At e A (A ⊗ B) := aa.assoc ab (S.square_left u ab)
  have bc : At e B (A ⊗ B) :=
    (bb.assoc ba (T.square_left u ba)).of_iso (Iso.refl B) (β_ B A)
  have q : At e ((A ⊗ A) ⊗ B) B :=
    (S.square_left u ab).assoc_inv bb (S.square_left u (T.square_left u ba).flip)
  let t := (α_ A A B) ≪≫ whiskerLeftIso A (β_ A B) ≪≫ (α_ A B A).symm
  have cc : At e (A ⊗ B) (A ⊗ B) := ac.flip.assoc ab (q.of_iso t (Iso.refl _))
  have all (x y : Fin 4) : At e (P.objects x) (P.objects y) := by
    fin_cases x <;> fin_cases y
    · exact At.unit u _
    · exact At.unit u _
    · exact At.unit u _
    · exact At.unit u _
    · exact (At.unit u _).flip
    · exact aa
    · exact ab
    · exact ac
    · exact (At.unit u _).flip
    · exact ba
    · exact bb
    · exact bc
    · exact (At.unit u _).flip
    · exact ac.flip
    · exact bc.flip
    · exact cc
  apply isMonoidal_of_simple_pairs (IsMultifusionCategory.semisimple (k := ℂ))
  intro i j
  obtain ⟨x,rfl⟩ := P.index.surjective i
  obtain ⟨y,rfl⟩ := P.index.surjective j
  have a := (all x y).of_iso (P.rep x).some.symm (P.rep y).some.symm
  rw [show Functor.LaxMonoidal.μ (𝟭 C) _ _ = 𝟙 _ from rfl, Category.id_comp]
  exact congrArg Iso.hom a

/-- A braided functor fixing both Fibonacci generators has a monoidal
comparison with the identity, even without an equivalence hypothesis. -/
theorem iso_of_fixed (a : A ≅ F.obj A) (b : B ≅ F.obj B) :
    ∃ e : 𝟭 C ≅ F, e.hom.IsMonoidal := by
  obtain ⟨da,⟨S⟩⟩ := P.generator_split 1 (.inl rfl)
  obtain ⟨db,⟨T⟩⟩ := P.generator_split 2 (.inr rfl)
  obtain ⟨i,hi⟩ := S.normalized da a
  obtain ⟨j,hj⟩ := T.normalized db b
  let w : ∀ x, P.objects x ≅ F.obj (P.objects x) :=
    Fin.cases (Functor.Monoidal.εIso F) (Fin.cases i (Fin.cases j
      (Fin.cases (tensor i j) (fun x => Fin.elim0 x))))
  obtain ⟨e,h⟩ := Semisimple.exists_iso_of_numbering ℂ (split_of_isAlgClosed _ ℂ)
    (IsMultifusionCategory.semisimple (k := ℂ)) (𝟭 C) F P.index P.objects
      (fun x => (P.rep x).some) w
  have u : e.app (𝟙_ C) = Functor.Monoidal.εIso F := h 0
  have ea : e.app A = i := h 1
  have eb : e.app B = j := h 2
  refine ⟨e,P.monoidal_of_generators e u (S.square da e u ?_) (T.square db e u ?_) ?_⟩
  · rw [ea]
    exact hi
  · rw [eb]
    exact hj
  · unfold At
    rw [ea,eb]
    exact h 3

end CatLib.Fibonacci.SquareFactors
