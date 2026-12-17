/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:41:05 +08:00
-/
module

public import CatLib.FusionCategory.Grading.HallTransport
public import CatLib.TensorCategory.Deequivariantization.IntrinsicDimension
public import CatLib.FusionCategory.Dimension.Condensation
public import CatLib.Models.FiniteGroupRepresentations.Dimension

/-! # Lifting a Hall subcategory of a de-equivariantization -/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory BraidedCategory GaloisAlgebra FiniteGroupRepresentations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
universe w
variable {k G : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [BraidedFusionCategory k C] (F : FDRep k G ⥤ C)
    [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (central : ∀ (V : FDRep k G) (X : C), Centralizes X (F.obj V))

omit [CharZero k] in
theorem nilpotent_modules (nil : IsNilpotentFusion C) :
    letI := braidedFusion F central
    IsNilpotentFusion (Modules F) := by
  let := braidedFusion F central
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  apply IsNilpotentFusion.of_dominant k (rightModuleMonad (algebra F).X).free nil
  intro M
  obtain ⟨r⟩ := RightModules.nonempty_freeRetract et.1.2 M
  exact ⟨M.A,M,r.i,𝟙 _,inferInstance,inferInstance⟩

theorem dim_modules :
    letI := braidedFusion F central
    fusionGlobalFPDim (C := Modules F) k = fusionGlobalFPDim (C := C) k / Nat.card G := by
  let := braidedFusion F central
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k G
  let b : Module.Basis G k (functions k G) := Pi.basisFun k G
  have d : fusionFPDim k (algebra F).X = Nat.card G := by
    change fusionFPDim k (F.obj (functions k G)) = _
    rw [fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank, Module.finrank_eq_nat_card_basis b]
  exact (RightModules.globalFPDim k _ (functionAlgebra_connectedEtale F)).trans (by rw [d])

variable [Fintype (SimpleClass C)]

/-- Every Hall subcategory of the de-equivariantization is invariant under
the action by translations. Equivariantization multiplies its order by |G|. -/
theorem lift_hall (nil : IsNilpotentFusion C) :
    letI := braidedFusion F central
    letI := SimpleClass.fintype k (Modules F)
    ∀ (S : ClosedSimpleClasses k (Modules F)) (n : ℕ), S.natOrder.Coprime n →
      (⊤ : ClosedSimpleClasses k (Modules F)).natOrder = S.natOrder * n →
      ∃ T : ClosedSimpleClasses k C, T.natOrder = Nat.card G * S.natOrder := by
  let A := algebra F
  let ρ := mapAction F (functionAlgebra k G) (rightTranslation k G)
  let := (functionAlgebra_connectedEtale F).1.1
  let := braidedFusion F central
  let := SimpleClass.fintype k (Modules F)
  let : CentralMonObj A.X := RightModules.braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful F⟩
  let := action F
  let := GaloisAlgebra.tensorAction k A ρ
  let : TensorGroupAction k G (Modules F) := GaloisAlgebra.tensorAction k A ρ
  let e := recovery F
  let : e.functor.Monoidal := comparisonMonoidal A ρ
  let : e.functor.Linear k := ⟨fun f r => EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalLinear.smul_whiskerRight r f A.X))⟩
  let := SimpleClass.fintype k (Equivariant F)
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.inverse.Monoidal := e.inverseMonoidal
  let : e.inverse.Additive := e.inverse_additive
  intro S n cop idx
  have h := nilpotent_modules F central nil
  obtain ⟨P,p⟩ := ClosedSimpleClasses.hall_equivariant k h G S cop idx
  obtain ⟨T,t,_⟩ := ClosedSimpleClasses.exists_image k e.inverse P
  refine ⟨T,?_⟩
  apply Nat.cast_injective (R := ℝ)
  rw [ClosedSimpleClasses.natOrder_cast nil,t,p,Nat.cast_mul,Nat.card_eq_fintype_card,
    ClosedSimpleClasses.natOrder_cast h]

end CatLib.Deequivariantization
