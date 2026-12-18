/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:34:30 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PerfectIntersection
public import CatLib.FusionCategory.Grading.NilpotentSubcategory
public import Mathlib.Algebra.Group.Shrink

/-! # Perfect subcategories in centers of nilpotent fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.PerfectFusion
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center
  ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 620000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {D C : Type (u+1)} [Category.{u} D] [BraidedFusionCategory k D]
  [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]

theorem grading_or_trivial (k : Type u) [Field k] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (nil : IsNilpotentFusion C) :
    fusionGlobalFPDim (C := C) k = 1 ∨
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (_ : Nontrivial G)
      (γ : FusionGrading k C G), γ.IsFaithful := by
  let U := fusionUniversalGradingGroup k C
  cases subsingleton_or_nontrivial U
  case inl =>
    left
    have all (n : ℕ) (X : C) : tensorUpperCentral n X := by
      induction n generalizing X with
      | zero => trivial
      | succ n ih =>
        apply adjointSubcategory_mono (show (⊤ : ObjectProperty C) ≤ tensorUpperCentral n from
          fun Y _ => ih Y)
        rw [← fusionUniversalGrading_neutral k C]
        exact fun _ _ => Subsingleton.elim _ _
    obtain ⟨n,hn⟩ := nil
    exact (fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits k).mpr (fun X => (hn X).mp (all n X))
  case inr =>
    right
    let : Finite U := fusionUniversalGradingGroup_finite k C
    let G := Shrink.{u} U
    let t : G ≃* U := { (equivShrink _).symm with map_mul' := equivShrink_symm_mul }
    let : Finite G := Finite.of_equiv _ t.symm.toEquiv
    let γ := fusionUniversalGrading k C
    refine ⟨G,inferInstance,Fintype.ofFinite G,t.symm.injective.nontrivial,
      { degree := fun i => t.symm (γ.degree i)
        mul_degree := fun i j l h => by rw [γ.mul_degree _ _ _ h,map_mul] },?_⟩
    exact t.symm.surjective.comp (fusionUniversalGrading_faithful k C)

theorem obstruction (perfect : ∀ X : D, adjointSubcategory (⊤ : ObjectProperty D) X)
    (big : 1 < fusionGlobalFPDim (C := D) k) (nil : IsNilpotentFusion C)
    (j : LinearBraidedEmbedding k D (Center C)) : HasNontrivialTannakianSubcategory k D := by
  let := SimpleClass.fintype k D
  by_contra no
  induction hn : Fintype.card (SimpleClass C) using Nat.strong_induction_on generalizing C with
  | h n ih =>
    rcases grading_or_trivial k nil with one | ⟨G,_,_,_,γ,hf⟩
    · let := SimpleClass.fintype k (Center C)
      have le := ClosedSimpleClasses.strictMono_fpDim.monotone
        (le_top : FusionImage.classes k j.F j.ff ≤ ⊤)
      rw [FusionImage.fpDim,ClosedSimpleClasses.fpDim_top,globalFPDim_center,one,one_pow] at le
      exact big.not_ge le
    let := SimpleClass.fintype k (γ.Component 1)
    have small : Fintype.card (SimpleClass (γ.Component 1)) < n := by
      rw [← hn,Fintype.card_congr (γ.componentSimpleEquiv 1)]
      apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      obtain ⟨g,hg⟩ := exists_ne (1 : G)
      obtain ⟨i,hi⟩ := hf g
      intro surj
      obtain ⟨x,rfl⟩ := surj i
      exact hg (hi.symm.trans x.property)
    obtain ⟨a⟩ := γ.perfect_step hf j perfect no
    exact ih _ small (γ.neutralClasses.nilpotent_subcategory nil) a rfl

/-- A nontrivial weakly group-theoretical braided fusion category
equal to its adjoint contains a nontrivial Tannakian subcategory. -/
theorem tannakian (weak : IsWeaklyGroupTheoreticalFusion k D)
    (perfect : ∀ X : D, adjointSubcategory (⊤ : ObjectProperty D) X)
    (big : 1 < fusionGlobalFPDim (C := D) k) : HasNontrivialTannakianSubcategory k D := by
  obtain ⟨N,nil,m⟩ := weak
  obtain ⟨e⟩ := m.nonempty_linearBraidedEquivalence
  let := SimpleClass.fintype k N.carrier
  let j : LinearBraidedEmbedding k D (Center D) :=
    { F := Center.ofBraided D, ff := centerOfBraidedFullyFaithful
      additive := ⟨fun {_ _ _ _} => Center.ext _ _ rfl⟩
      linear := ⟨fun _ _ => Center.ext _ _ rfl⟩ }
  let t : LinearBraidedEmbedding k (Center D) (Center N.carrier) :=
    { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor }
  exact obstruction perfect big nil (j.trans t)

end CatLib.PerfectFusion
