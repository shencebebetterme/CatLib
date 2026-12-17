/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:19:34 +08:00
-/
module

public import CatLib.TensorCategory.GroupRingCategorification
public import CatLib.FusionCategory.Pointed.VertexReconstruction

/-! # Extracting the cocycle of a categorified group ring from its multiplication maps -/

@[expose] public section
noncomputable section
namespace CatLib.Categorification
open CategoryTheory MonoidalCategory PointedFusionCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k] {C : Type*} [Category.{u} C]
    [FusionCategory k C] (R : Categorification (groupRingBased G) k C)
abbrev productRep (a : G) := (R.indices a).rep
local notation "X" => productRep R

def productBasis (a b : G) {d : G} (p : a*b = d) : (X) d ≅ (X) a ⊗ (X) b :=
  eqToIso (congrArg (X) p.symm) ≪≫ (R.groupRingMulIso a b).symm

def leftTree (a b c : G) : (X) (a*b*c) ≅ (X) a ⊗ (X) b ⊗ (X) c :=
  R.productBasis (a*b) c rfl ≪≫ whiskerRightIso (R.productBasis a b rfl) _ ≪≫ α_ _ _ _

def rightTree (a b c : G) : (X) (a*b*c) ≅ (X) a ⊗ (X) b ⊗ (X) c :=
  R.productBasis a (b*c) (mul_assoc a b c).symm ≪≫ whiskerLeftIso _ (R.productBasis b c rfl)

/-- Scalar ratio between the two products of three chosen representatives. -/
def productScalar (a b c : G) : kˣ :=
  (exists_unit_smul_id (split_of_isAlgClosed C k ((X) (a*b*c)))
    (R.leftTree a b c ≪≫ (R.rightTree a b c).symm)).choose

theorem productScalar_spec (a b c : G) :
    (R.productBasis (a*b) c rfl).hom ≫ (R.productBasis a b rfl).hom ▷ (X) c ≫
        (α_ ((X) a) ((X) b) ((X) c)).hom =
      (R.productScalar a b c : k) •
        ((R.productBasis a (b*c) (mul_assoc a b c).symm).hom ≫ (X) a ◁ (R.productBasis b c rfl).hom) := by
  change (R.leftTree a b c).hom = (R.productScalar a b c : k) • (R.rightTree a b c).hom
  apply (cancel_mono (R.rightTree a b c).inv).mp
  rw [Linear.smul_comp,Iso.hom_inv_id]
  exact (exists_unit_smul_id (split_of_isAlgClosed C k ((X) (a*b*c)))
    (R.leftTree a b c ≪≫ (R.rightTree a b c).symm)).choose_spec

theorem productScalar_cocycle : IsAssociatorCocycle R.productScalar := by
  obtain ⟨ρ,hρ,E,lin,⟨mon⟩,lines⟩ := reconstructWithLabels k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) R.indices ⟨R.groupRingUnitIso⟩
    (fun a b => ⟨(R.groupRingMulIso a b).symm⟩)
  let := E.inverseMonoidal
  let i (a : G) := E.inverse.mapIso (lines a).some.symm ≪≫ (E.unitIso.app _).symm
  obtain ⟨j,hj⟩ := cohomologous_of_vertices (X) R.productBasis R.productScalar_spec hρ E.inverse i
  have e (a b c : G) : R.productScalar a b c = ρ a b c / associatorCoboundary j a b c :=
    by rw [hj a b c, mul_div_cancel_right]
  intro a b c d
  simp only [e,div_mul_div_comm,hρ a b c d,associatorCoboundary_isCocycle j a b c d]

theorem productScalar_equivalence :
    ∃ E : TwistedGradedVec R.productScalar R.productScalar_cocycle ≌ C, E.functor.Linear k ∧
      Nonempty E.functor.Monoidal ∧ ∀ a, Nonempty (E.functor.obj (GradedVec.line k a) ≅ (X) a) :=
  reconstructWithVertices (X) R.productBasis R.productScalar_spec R.productScalar_cocycle R.indices
    (fun _ => Iso.refl _) R.groupRingUnitIso

end CatLib.Categorification
