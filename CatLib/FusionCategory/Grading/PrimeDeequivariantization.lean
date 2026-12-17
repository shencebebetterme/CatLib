/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:08:34 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimeCentralRepresentation
public import CatLib.FusionCategory.CondensationInduction
public import CatLib.TensorCategory.Condensation.CentralTensor
public import CatLib.TensorCategory.Deequivariantization.RegularFrame
public import CatLib.TensorCategory.Deequivariantization.BraidedFusion

/-! # Faithful gradings of prime-order de-equivariantizations

In EGNO 9.13.2, free induction sends the central representation category to
sums of the regular module. Nondegeneracy makes its central lift fully
faithful, so the construction of Proposition 9.13.1 applies.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory Limits CentralCondensation
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (F : FDRep k G ⥤ C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

omit [IsAlgClosed k] [CharZero k] in
/-- A basis of V splits the free module on its image into copies of the
regular module, the unit for the relative tensor product. -/
theorem free_isSumOfTensorUnits (V : FDRep k G) :
    letI := RightModules.fusion k (algebra F).X (functionAlgebra_connectedEtale F)
    IsSumOfTensorUnits (((rightModuleMonad (algebra F).X).free).obj (F.obj V)) := by
  let := (functionAlgebra_connectedEtale F).1.1
  let := RightModules.fusion k (algebra F).X (functionAlgebra_connectedEtale F)
  let b := Module.finBasis k V
  refine ⟨_, ⟨⟨biproduct.lift (fun i => moduleRow F V (b.coord i)),
    biproduct.desc (fun i => moduleColumn F V (b i)), ?_, ?_⟩⟩⟩
  · rw [biproduct.lift_desc]
    exact sum_moduleRow_column F V b
  · apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, moduleColumn_row, Category.comp_id]
    by_cases h : i = j
    · subst j
      simp [Module.Basis.coord_apply]
      rfl
    · simp [Module.Basis.coord_apply, h, biproduct.ι_π_ne _ h]

/-- A nondegenerate braided fusion category containing Rep(G) for a group
of prime order has a faithfully G-graded de-equivariantization. -/
theorem exists_grading_of_prime (nd : IsMugerNondegenerate C) (hp : (Nat.card G).Prime) :
    letI := RightModules.fusion k (algebra F).X (functionAlgebra_connectedEtale F)
    letI := SimpleClass.fintype k (Modules F)
    ∃ γ : FusionGrading k (Modules F) G, γ.IsFaithful := by
  let A := (algebra F).X
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  let := RightModules.fusion k A et
  let := (RightModules.fusion k A et).rigid
  let := SimpleClass.fintype k (Modules F)
  let : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let : (induction A).Monoidal := inductionMonoidal A
  let : (F ⋙ induction A).Monoidal := Functor.Monoidal.instComp F (induction A)
  apply FiniteGroupRepresentations.exists_grading_of_prime_central_rep
    (F ⋙ induction A) ((Functor.FullyFaithful.ofFullyFaithful F).comp (inductionFullyFaithful k A nd et.2)) _ hp
  intro V
  obtain ⟨n, ⟨e⟩⟩ := free_isSumOfTensorUnits F V
  exact ⟨n, ⟨(inductionForgetIso A).app (F.obj V) ≪≫ e⟩⟩

end CatLib.Deequivariantization
