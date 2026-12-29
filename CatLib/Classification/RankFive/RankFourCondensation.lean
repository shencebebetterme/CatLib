/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:49:49 +08:00
-/
module

public import CatLib.Classification.RankFour.Automorphism
public import CatLib.TensorCategory.Equivariantization.InductionGram
public import CatLib.TensorCategory.Equivariantization.CategoricalDimension
public import CatLib.TensorCategory.Deequivariantization.BraidedRecovery

/-! # Rank-five sphericality from a transparent quotient of rank four

Equivariantizing a rank-four category by an action of order two fixing
each simple would produce rank eight. A rank-five equivariantization
therefore has a moving simple in its quotient. This excludes the mixed
Fibonacci product, and the intrinsic and Perron dimensions scale by
the same rational integer under equivariantization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoricalGroupAction FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

namespace EquivariantObject

variable {C D G : Type*} [Category* C] [Category* D]
  [FusionCategory ℂ C] [FusionCategory ℂ D] [Group G] [Fintype G]
  [CategoricalGroupAction G D] [TensorGroupAction ℂ G D]
  (e : C ≌ EquivariantObject G D)

include e

/-- A strict rank bound for a small group forces a nontrivial permutation
of the isomorphism classes of simples in the original category. -/
theorem moved_of_rank_lt (small : Fintype.card G ≤ 3)
    (strict : Nat.card (SimpleClass C) < Fintype.card G * Nat.card (SimpleClass D)) :
    ∃ (g : G) (x : SimpleClass D), ¬ Nonempty ((act D g).obj x.rep ≅ x.rep) := by
  by_contra! fixed
  exact strict.ne ((Nat.card_congr (SimpleClass.equivOfEquivalence e)).trans
    (rank_eq_of_fixes_simples ℂ small fixed))

variable [e.functor.Linear ℂ] [e.functor.Monoidal]

/-- The same complex automorphism conjugates both global dimensions
to their respective Perron dimensions. -/
theorem conjugate_dimension_iff (σ : ℂ ≃ₐ[ℚ] ℂ)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ j : SimpleClass D, j.rep ≅ (doubleDual D).obj j.rep) :
    σ (categoricalDimOfIso ℂ s) = (fusionGlobalFPDim (C := C) ℂ : ℂ) ↔
    σ (categoricalDimOfIso ℂ t) = (fusionGlobalFPDim (C := D) ℂ : ℂ) := by
  let := Functor.additive_of_preserves_binary_products e.functor
  let v := simpleDoubleDualIso (C := EquivariantObject G D) ℂ
  rw [categoricalDimOfIso_equivalence ℂ s v e, globalCategoricalDim ℂ G D t v,
    fusionGlobalFPDim_equivalence ℂ e, globalFPDim ℂ G D,
    map_mul,map_natCast,Complex.ofReal_mul,Complex.ofReal_natCast]
  exact mul_right_inj' (NeZero.ne (Fintype.card G : ℂ))

/-- The only obstruction in the rank-four dichotomy would force equality
in the general rank bound. -/
theorem rank_four_conjugate_dimension (small : Fintype.card G ≤ 3)
    (strict : Nat.card (SimpleClass C) < Fintype.card G * Nat.card (SimpleClass D))
    (four : Nat.card (SimpleClass D) = 4)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ s) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  obtain ⟨g,x,moved⟩ := moved_of_rank_lt e small strict
  let t := simpleDoubleDualIso (C := D) ℂ
  obtain ⟨σ,h⟩ := RankFour.conjugate_dimension_of_moved (act D g) four moved t
  exact ⟨σ,(conjugate_dimension_iff e σ s t).mpr h⟩

end EquivariantObject

namespace RankFive
open Deequivariantization
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5)
    {G : Type} [Group G] [Fintype G] (F : FDRep ℂ G ⥤ C)
    [F.Braided] [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful]
    (tr : ∀ V X, Centralizes X (F.obj V))
    (size : Nat.card G = 2)
    (four : letI := RightModules.fusion ℂ (algebra F).X (functionAlgebra_connectedEtale F)
            Nat.card (SimpleClass (Modules F)) = 4)

include rank tr size four

/-- A rank-five braided category with a transparent order-two quotient
of rank four has a pseudo-unitary complex conjugate. -/
theorem galois_pseudoUnitary_of_transparent_two_rank_four :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C := C) σ.toRingEquiv; IsPseudoUnitary C := by
  let := braidedFusion F tr
  let := quotientBraided F tr
  obtain ⟨a,t,b,e,l,m,_⟩ := recovered F tr
  have order : Fintype.card G = 2 := Nat.card_eq_fintype_card.symm.trans size
  have strict : Nat.card (SimpleClass C) < Fintype.card G * Nat.card (SimpleClass (Modules F)) := by
    rw [Nat.card_eq_fintype_card,rank,order,show Nat.card (SimpleClass (Modules F)) = 4 from four]
    decide
  let s := simpleDoubleDualIso (C := C) ℂ
  obtain ⟨σ,h⟩ := EquivariantObject.rank_four_conjugate_dimension e (by omega) strict four s
  exact ⟨σ,pseudoUnitary_conjugate_of_dimension σ s h⟩

/-- No pre-existing pivot or positive spherical structure is needed. -/
theorem spherical_of_transparent_two_rank_four : AdmitsSphericalStructure C := by
  obtain ⟨σ,pu⟩ := galois_pseudoUnitary_of_transparent_two_rank_four rank F tr size four
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  exact IntrinsicSphericalization.spherical_of_pseudoUnitary pu

end RankFive
end CatLib
