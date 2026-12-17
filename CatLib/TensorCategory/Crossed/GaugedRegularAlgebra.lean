/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:09:22 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TannakianRecovery
public import CatLib.TensorCategory.Crossed.RepresentationEmbedding
public import CatLib.TensorCategory.Deequivariantization.RepRecovery

/-! # The regular algebra of the gauged representation embedding

The two descriptions of the function algebra in the equivariantization
have the same half-braiding. Consequently the canonical isomorphism with
induction of the unit is a central, translation-compatible change of scalars
for the ambient braiding obtained from the crossed category.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding

open CategoryTheory MonoidalCategory CategoricalGroupAction EquivariantObject
open Deequivariantization FiniteGroupRepresentations RightModules
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] {γ : FusionGrading k C G}
    (b : CrossedBraiding γ)

local notation "E" => EquivariantObject G C
local notation "A" => algebra (gaugedRep k G C)
local notation "R" => regularAlgebra G C
local notation "σ" => GaloisAlgebra.mapAction (gaugedRep k G C)
  (functionAlgebra k G) (rightTranslation k G)

/-- The scalar change from the induced unit to the actual function
algebra, using the half-braiding in the gauged category. -/
def gaugedBaseChange :
    letI := b.gauging
    letI := b.gaugedRepBraided
    letI : IsCommMonObj (A).X := Functor.isCommMonObj_obj
      (F := gaugedRep k G C) (M := (functionAlgebra k G).X)
    letI := braidedCentralMonObj A
    CentralMonObj.BaseChange (𝟭 E) R A := by
  letI := b.gauging
  letI := b.gaugedRepBraided
  letI : IsCommMonObj (A).X := Functor.isCommMonObj_obj
    (F := gaugedRep k G C) (M := (functionAlgebra k G).X)
  letI := braidedCentralMonObj A
  let a := RegularRep.frame k G C
  refine ⟨a.regularAlgebraIso ≪≫ (Functor.mapMonIdIso.app R).symm, fun Y => ?_⟩
  have eq : (β_ (A).X Y).hom =
      (((RegularRep.functor k G C).obj (functionAlgebra k G).X).2.β Y).hom :=
    EquivariantObject.Hom.ext (b.gauging_rep_hom (functionAlgebra k G).X Y)
  change (β_ (A).X Y).hom ≫ Y ◁ (a.regularIso.hom ≫ 𝟙 _) ≫ 𝟙 _ =
    (a.regularIso.hom ≫ 𝟙 _) ▷ Y ≫ 𝟙 _ ≫ ((regularCentral G C).2.β Y).hom
  rw [eq, Category.comp_id, Category.comp_id, Category.id_comp]
  exact a.regularIso_central Y

/-- Under the scalar change, every right translation is preserved. -/
theorem gaugedBaseChange_intertwines :
    letI := b.gauging
    letI := b.gaugedRepBraided
    letI : IsCommMonObj (A).X := Functor.isCommMonObj_obj
      (F := gaugedRep k G C) (M := (functionAlgebra k G).X)
    letI := braidedCentralMonObj A
    b.gaugedBaseChange.Intertwines (regularRightTranslation G C) σ :=
  fun g => (RegularRep.frame k G C).regularBaseChange_intertwines g

end CatLib.CrossedBraiding
