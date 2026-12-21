/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:01:37 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.SplitFactors
public import CatLib.FusionCategory.Fermionic.LevelTwo

/-! # Sixteen closures for every split super-modular category -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

set_option synthInstance.maxSize 4096
variable {D : Witt.Model ℂ}

/-- In the split case, the Witt class is already a complete invariant
of the ambient braided category. -/
theorem split_equivalence (s : Split B) (x : Extends B X) (y : Extends B Y)
    (w : classOf X = classOf Y) : RibbonEquivalent X Y := by
  obtain ⟨D,⟨e⟩⟩ := s
  obtain ⟨M,f,d,⟨p⟩⟩ := x.factor e
  obtain ⟨N,g,t,⟨q⟩⟩ := y.factor e
  have eq : classOf M = classOf N := add_left_cancel (p.add.trans (w.trans q.add.symm))
  have phase (Z : Witt.Model ℂ) (h : Z.HasFermion) (dz : fusionGlobalFPDim (C := Z.C) ℂ = 4) :
      ∃ a, FermionicFour Z a := by
    let := SimpleClass.fintype ℂ Z.C
    have pu : IsPseudoUnitary Z.C := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
      ⟨4,by norm_num; exact dz⟩
    obtain ⟨r,hr⟩ := pseudoUnitary_iff_positiveRibbon.mp pu
    exact ⟨_,FermionicFour.of_ribbon h dz hr rfl⟩
  obtain ⟨a,m⟩ := phase M f d
  obtain ⟨b,n⟩ := phase N g t
  obtain ⟨i,_⟩ := (ribbon_iff m n).mpr ((charge_injective m n).mp eq)
  let j := p.compare (q.precompose (X' := D) (Y' := M) .refl i)
  exact ⟨j,fun r u hr hu => hr.map_app hu j.equiv.functor j.equiv.fullyFaithfulFunctor⟩

/-- The product family consists of actual extensions and exhausts the
ribbon equivalence classes, with a unique index for each extension. -/
theorem split_products (e : LinearBraidedEquivalence ℂ D.tensorSVec.C B.C) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, FermionicFour (U i) (Ising.ζ ^ i.val) ∧
      HasUnitary (U i) ∧ Extends B (D.tensor (U i))) ∧
      ∀ Y, Extends B Y → ∃! i, RibbonEquivalent Y (D.tensor (U i)) := by
  obtain ⟨A,c,u,⟨f⟩,_,U,p,_⟩ := sVec_sixteen
  have ext (i : Fin 16) : Extends B (D.tensor (U i)) := by
    obtain ⟨⟨j,_⟩,_,_⟩ := unitary_iff.mp (p i).1
    let a : LinearBraidedEmbedding ℂ (SVec ℂ) A.C :=
      { F := f.equiv.functor, ff := f.equiv.fullyFaithfulFunctor }
    exact product_closure (E := U i) e (a.trans j) (p i).2.dim
  have cl (i : Fin 16) : classOf (D.tensor (U i)) =
      classOf D + i.val • classOf Ising.model := by
    obtain ⟨V,v,t⟩ := representatives i.val
    rw [tensor_class, ((p i).2.class_eq v).trans t]
  refine ⟨U,fun i => ⟨(p i).2,(unitary_iff.mp (p i).1).2.1,ext i⟩,fun Y y => ?_⟩
  obtain ⟨M,m,d,⟨r⟩⟩ := y.factor e
  obtain ⟨i,h⟩ := four_class d m
  have eq : classOf Y = classOf (D.tensor (U i)) := by rw [← r.add,h,cl]
  refine ⟨i,split_equivalence ⟨D,⟨e⟩⟩ y (ext i) eq,?_⟩
  rintro j ⟨a,_⟩
  have z := (Witt.of_equivalence (X := Y) (Y := D.tensor (U j)) a).symm.trans eq
  rw [cl,cl] at z
  exact distinct (add_left_cancel z)

/-- Corollary 3.12. For a unitary modular factor the sixteen representatives
are themselves unitary modular closures with unitary inclusions. -/
theorem split_sixteen [CStarCategory B.C] [UnitaryMonoidalCategory B.C]
    (e : LinearBraidedEquivalence ℂ D.tensorSVec.C B.C) (a : HasUnitary D)
    (p : IsPseudoUnitary D.C) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, UnitaryExtends B (U i)) ∧
      ∀ Y, Extends B Y → ∃! i, RibbonEquivalent Y (U i) := by
  obtain ⟨U,t,all⟩ := split_products e
  exact ⟨fun i => D.tensor (U i), fun i => unitary_iff.mpr ⟨(t i).2.2,a.tensor (t i).2.1,
    (D.tensorProduct (U i)).pseudoUnitary p (t i).1.pu⟩,all⟩

end CatLib.Fermionic
