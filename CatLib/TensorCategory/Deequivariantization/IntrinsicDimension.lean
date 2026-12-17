/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:34:55 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.BraidedFusion
public import CatLib.TensorCategory.Condensation.AlgebraIso
public import CatLib.TensorCategory.Equivariantization.CategoricalDimension
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence

/-! # Intrinsic categorical dimension under de-equivariantization -/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory BraidedCategory GaloisAlgebra FiniteGroupRepresentations FusionCenter
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [BraidedFusionCategory k C] (F : FDRep k G ⥤ C)
    [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

/-- For a Tannakian function algebra the global categorical dimension of its
category of modules is the ambient dimension divided by the group order. -/
theorem categoricalDim_eq_card_mul_modules
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    letI := RightModules.fusion k (algebra F).X (functionAlgebra_connectedEtale F)
    ∀ (t : ∀ i : SimpleClass (Modules F), i.rep ≅ (doubleDual _).obj i.rep),
      categoricalDimOfIso k s = Fintype.card G * categoricalDimOfIso k t := by
  let A := algebra F
  let ρ := mapAction F (functionAlgebra k G) (rightTranslation k G)
  let := (functionAlgebra_connectedEtale F).1.1
  let := RightModules.fusion k A.X (functionAlgebra_connectedEtale F)
  let : CentralMonObj A.X := RightModules.braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful F⟩
  let := action F
  let := GaloisAlgebra.tensorAction k A ρ
  let : RigidCategory (Modules F) := (RightModules.fusion k A.X (functionAlgebra_connectedEtale F)).rigid
  let : TensorGroupAction k G (Modules F) := GaloisAlgebra.tensorAction k A ρ
  let e := recovery F
  let : e.functor.Monoidal := comparisonMonoidal A ρ
  let : e.functor.Linear k := ⟨fun f r => EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalLinear.smul_whiskerRight r f A.X))⟩
  let := SimpleClass.fintype k (Equivariant F)
  let v := simpleDoubleDualIso (C := Equivariant F) k
  intro t
  exact (categoricalDimOfIso_equivalence k s v e).trans
    (EquivariantObject.globalCategoricalDim k G (Modules F) t v)

end CatLib.Deequivariantization
