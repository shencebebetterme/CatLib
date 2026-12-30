/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:37:31 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Reduction
public import CatLib.Classification.RankFour.IzumiXu.Unitary
public import CatLib.FusionCategory.Unitarity.Equivariantization.Descent

/-! # Unitary recognition for the equivariantized Izumi–Xu rule

The tensor reduction gives a reflection of a multiplicity-six near-group
category. Both intrinsic dimension and Frobenius–Perron dimension divide
by two on passing to this quotient. This lets the positive near-group
classification apply without any assumption on the original action.
-/

@[expose] public section
namespace CatLib.RankFive.Izumi
open CategoryTheory CyclicTwo CategoricalGroupAction TensorCategory GradedHilbert FusionTable
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1050000
universe u v

local notation "T" => table Model.izumiEquivariantization
local notation "R" => RankFour.Model.nearGroupC3Six.table

section
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C] {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable ℂ e = T)
include h

/-- The same comparison that recovers the rank-four quotient can be
realized on the two Hilbert models, with a unitary forgetful functor. -/
theorem unitary_reduction (p : IsPseudoUnitary C) :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : FusionCategory ℂ D)
      (_ : CategoricalGroupAction Two D) (_ : TensorGroupAction ℂ Two D)
      (f : Fin 4 ≃ SimpleClass D) (E : C ≌ EquivariantObject Two D)
      (_ : E.functor.Monoidal) (_ : E.functor.Additive) (_ : E.functor.Linear ℂ)
      (U : UnitaryModel D) (V : UnitaryModel C),
      categoryTable ℂ f = R ∧
      (∀ i : SimpleClass D, SimpleClass.mapEquivalence (act D flip) i = fusionDualClass ℂ i) ∧
      U.RealizesForget Two (V.postcompose E) := by
  obtain ⟨D,c,d,g,t,f,hf,a,b⟩ := tensor_reduction h
  obtain ⟨E,m,l,r⟩ := (isTensorEquivalent_iff ℂ _ _).mp b
  obtain ⟨U,V,w⟩ := UnitaryModel.of_pseudoUnitary_along E
    (IzumiXu.Classification.unitaryModel_iff .six f hf).mpr p
  exact ⟨D,c,d,g,t,f,E,m,l,r,U,V,hf,a,w⟩

theorem unitaryModel_iff :
    Nonempty (UnitaryModel C) ↔ IsPseudoUnitary C := by
  refine UnitaryModel.iff_of_pseudoUnitary fun p => ?_
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,V,_⟩ := unitary_reduction h p
  exact ⟨V⟩

end

theorem unitary_of_pseudoUnitary (P : Realization ℂ (table_laws .izumiEquivariantization)) :
    IsPseudoUnitary P.C → Nonempty (UnitaryModel P.C) :=
  (unitaryModel_iff P.table_eq).mpr

/-- Every realization is a scalar conjugate of a unitarizable one. -/
theorem exists_unitary_conjugate (P : Realization ℂ (table_laws .izumiEquivariantization)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, Nonempty (UnitaryModel (P.conjugate σ.toRingEquiv).C) := by
  obtain ⟨σ,p⟩ := (spherical_and_pseudoUnitary (C := P.C)
    ((Nat.card_congr P.labels.symm).trans (Nat.card_fin _))).2
  exact ⟨σ,unitary_of_pseudoUnitary _ p⟩

/-- On the positive branch, precisely the embeddings that fix √3 keep
a unitary model. This criterion requires no marked action on the simples. -/
theorem unitary_conjugate_iff (P : Realization ℂ (table_laws .izumiEquivariantization))
    (p : IsPseudoUnitary P.C) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    Nonempty (UnitaryModel (P.conjugate σ.toRingEquiv).C) ↔
      σ (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) := by
  rw [unitaryModel_iff (P.conjugate σ.toRingEquiv).table_eq,
    P.pseudoUnitary_conjugate_iff,P.pseudoUnitary_iff.mp p,
    (sharp_global_dimension .izumiEquivariantization).2.mpr rfl]
  push_cast
  rw [map_add,map_mul,map_ofNat,map_ofNat,add_right_inj]
  exact mul_right_inj' (by norm_num)

/-- No unitary equivalence classes are lost inside the Perron fiber. -/
noncomputable def unitaryClasses :
    Quotient (UnitaryRealization.tensorSetoid.{u,v} (table_laws .izumiEquivariantization)) ≃
      Realization.DimensionFiber.{u,v} (table_laws .izumiEquivariantization) ((T).globalFPDim : ℂ) :=
  UnitaryRealization.perronEquiv _ unitary_of_pseudoUnitary

end CatLib.RankFive.Izumi
