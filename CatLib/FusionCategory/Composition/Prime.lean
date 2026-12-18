/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:01:01 +08:00
-/
module

public import CatLib.FusionCategory.Composition.SimpleImage
public import CatLib.FusionCategory.Grading.DisjointAdjoint
public import CatLib.FusionCategory.Grading.PointedCentralizer

/-! # Noncentralizing simple Tannakian subcategories have prime order -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open Tannaka FiniteGroupRepresentations ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
variable {C : Type (u+1)} [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] {L : Type u} [Group L] [Fintype L]
attribute [local instance] nonzero

variable (j : LinearBraidedEmbedding k (FDRep k G) C) (i : LinearBraidedEmbedding k (FDRep k L) C)

omit [IsAlgClosed k] [CharZero k] [Fintype G] in
theorem commutative_of_line [IsSimpleGroup G] (V : FDRep k G)
    (one : Module.finrank k V = 1) (nontriv : ¬ ∀ g, Action.ρ V g = 1) :
    IsMulCommutative G := by
  let R : Representation k G V := V.ρ
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R.ker with zero | all
  · have inj := (MonoidHom.ker_eq_bot_iff R).mp zero
    refine ⟨⟨fun a b => inj ?_⟩⟩
    obtain ⟨x,hx,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one one (R a)
    obtain ⟨y,hy,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one one (R b)
    rw [map_mul,map_mul,hx,hy]
    ext v
    exact smul_comm x y v
  · exfalso
    apply nontriv
    intro g
    have hg : R g = 1 := MonoidHom.mem_ker.mp (by rw [all]; trivial)
    apply End.ext
    apply InducedCategory.hom_ext
    exact ModuleCat.hom_ext hg

omit [CharZero k] [Fintype (SimpleClass C)] in
theorem disjoint_simples {S T : ClosedSimpleClasses k C} (d : Disjoint S T) :
    ∀ a, S.mem a → T.mem a → a = fusionUnitClass k := by
  intro a ha hb
  have m : (S ⊓ T).mem a := ⟨ha,hb⟩
  rw [d.eq_bot,bottom_eq_trivial] at m
  exact m

variable [IsSimpleGroup G] [IsSimpleGroup L]
theorem prime_of_not_centralizing (h : ¬ image i ≤ (image j).centralizer) :
    (Nat.card G).Prime := by
  have d := (image_atom i).disjoint_of_ne (image_atom j)
    (fun eq => h (eq.symm ▸ (image_even i).1))
  have c := disjoint_adjoint _ _ (disjoint_simples d)
  have zero := ((image_atom j).le_iff.mp (image j).adjoint_le_self).resolve_right
    (fun eq => h (by rwa [eq] at c))
  let := SimpleClass.fintype k (FDRep k G)
  suffices ab : IsMulCommutative G from Group.is_simple_iff_prime_card.mp inferInstance
  by_contra nonab
  have small : (⊤ : ClosedSimpleClasses k (FDRep k G)) ≤ trivial k := by
    intro a _
    have inv : IsTensorInvertible a.rep := by
      apply (tensor_dual_trivial_iff_invertible (k := k) a.rep).mp
      apply (isSumOfTensorUnits_map_iff j.F j.ff _).mp
      have mem := image_adjoint j (a.rep ⊗ (a.repᘁ : FDRep k G))
        (fun _ _ _ gen => gen _ ⟨a.rep,trivial,inferInstance,⟨Iso.refl _⟩⟩)
      rw [zero,bottom_eq_trivial,trivial_property] at mem
      exact mem
    have one := fusionFPDim_rep_of_invertible k a inv
    rw [fusionFPDim_eq_finrank] at one
    have tr : ∀ g, Action.ρ a.rep g = 1 := by
      by_contra ne
      exact nonab (commutative_of_line a.rep (by exact_mod_cast one) ne)
    let := FusionCategory.simpleUnit (C := FDRep k G) k
    obtain ⟨e⟩ := trivial_iso a.rep tr
    exact ((trivial k).simple_rep a).mp ((trivial k).property.prop_of_iso e
      (ObjectProperty.prop_unit _))
  have le := strictMono_fpDim.monotone small
  rw [fpDim_top,globalFPDim,fpDim_trivial] at le
  exact (Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial G)).not_ge
    (by exact_mod_cast le)

end CatLib.FusionSeries
