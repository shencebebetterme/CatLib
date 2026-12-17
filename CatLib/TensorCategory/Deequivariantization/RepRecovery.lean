/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:02:02 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.RepRegularAlgebra
public import CatLib.TensorCategory.Deequivariantization.EquivariantBaseChange
public import CatLib.TensorCategory.Deequivariantization.RecoveryAction
public import CatLib.TensorCategory.Equivariantization.MonoidalComposition

/-!
# Recovering an action using the representation embedding

Let `K : Repₖ(G) ⥤ Z(Cᴳ)` realize the canonical equivariant copowers of the
unit. Changing scalars along `K(kᴳ) ≅ Ind(𝟙)` transports equivariant tensor
recovery to the de-equivariantization defined by the actual image of `kᴳ`.
This direction requires no division by the order of the group.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.RepFrame
open CategoryTheory MonoidalCategory CategoricalGroupAction Limits
open FiniteGroupRepresentations Deequivariantization
open scoped CentralMonObj MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {C : Type*} [Category* C]
    [MonoidalCategory C] [Abelian C] [Linear k C] [RigidCategory C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    {K : FDRep k G ⥤ Center (EquivariantObject G C)} [K.Braided] (a : RepFrame K)

local notation "E" => EquivariantObject G C
local notation "R" => regularAlgebra G C
local notation "L" => K ⋙ Center.forget (E)
local notation "M" => algebra (L)
local notation "ρ" => regularRightTranslation G C
local notation "σ" => GaloisAlgebra.mapAction (L) (functionAlgebra k G) (rightTranslation k G)

/-- Identify the central algebra `K(kᴳ)` with `Ind(𝟙)` along the identity functor. -/
def regularBaseChange :
    letI := centralStructure K
    CentralMonObj.BaseChange (𝟭 (E)) (R) (M) := by
  letI := centralStructure K
  refine ⟨a.regularAlgebraIso ≪≫ (Functor.mapMonIdIso.app (R)).symm, fun Y => ?_⟩
  change ((K.obj (functionAlgebra k G).X).2.β Y).hom ≫ Y ◁ (a.regularIso.hom ≫ 𝟙 _) ≫ 𝟙 _ =
    (a.regularIso.hom ≫ 𝟙 _) ▷ Y ≫ 𝟙 _ ≫ ((regularCentral G C).2.β Y).hom
  rw [Category.comp_id, Category.comp_id, Category.id_comp]
  exact a.regularIso_central Y

/-- The two scalar actions are matched element by element. -/
theorem regularBaseChange_intertwines :
    letI := centralStructure K
    a.regularBaseChange.Intertwines (ρ) (σ) := by
  intro g
  change (K.map (FiniteGroupRepresentations.translate k G g)).f ≫ (a.regularIso.hom ≫ 𝟙 _) =
    (a.regularIso.hom ≫ 𝟙 _) ≫ regularTranslate C g
  rw [Category.comp_id, a.regularIso_translate]

/-- Changing the model of the regular algebra gives an equivariant equivalence
`(Cᴳ)_{Ind(𝟙)} ≌ (Cᴳ)_{K(kᴳ)}`. -/
def moduleComparison :
    letI := regularModuleAction G C
    letI := Deequivariantization.action (L)
    ModuleEquivalence (Discrete G) (RightModules (Mon.X (R))) (Modules (L)) := by
  letI := centralStructure K
  exact a.regularBaseChange.equivariantEquivalence (ρ) (σ) a.regularBaseChange_intertwines

/-- Recover the original action by induction followed by the canonical scalar change. -/
def equivariantRecovery :
    letI := Deequivariantization.action (L)
    ModuleEquivalence (Discrete G) C (Modules (L)) := by
  letI := Deequivariantization.action (L)
  letI := regularModuleAction G C
  let F := recoveryEquivariant G C
  let H := a.moduleComparison
  exact { toModuleFunctor := F.toModuleFunctor.comp H.toModuleFunctor
          isEquivalence := inferInstanceAs (F.toFunctor ⋙ H.toFunctor).IsEquivalence }

/-- The recovered equivalence is a tensor equivalence for the relative tensor product. -/
@[instance_reducible] def recoveryMonoidal :
    letI := Deequivariantization.action (L)
    letI := moduleTensor K
    a.equivariantRecovery.toFunctor.Monoidal := by
  letI := centralStructure K
  exact inferInstanceAs ((EquivariantObject.recovery G C).functor ⋙ a.regularBaseChange.functor).Monoidal


variable [∀ g : G, (act C g).Linear k]

/-- The equivalence `C ≌ (Cᴳ)_{K(kᴳ)}` preserves `k`-linear combinations of arrows. -/
theorem recovery_linear :
    letI := Deequivariantization.action (L)
    a.equivariantRecovery.toFunctor.Linear k := by
  let := centralStructure K
  exact (inferInstance : ((EquivariantObject.recovery G C).functor ⋙ a.regularBaseChange.functor).Linear k)

/-- For the recovered tensor equivalence `J`, every coherent comparison
`S_g ∘ J ≅ J ∘ T_g` is monoidal. Here `S` is the action on the modules
over the actual algebra `K(kᴳ)` by right translation. -/
theorem recovery_lineator_monoidal (g : G) :
    letI := Deequivariantization.action (L)
    letI := moduleTensor K
    letI := tensorAction K
    letI := a.recoveryMonoidal
    (lineatorIso a.equivariantRecovery.toFunctor g).hom.IsMonoidal := by
  let := centralStructure K
  let := translations_central K
  let := Deequivariantization.action (L)
  let := moduleTensor K
  let := tensorAction K
  let := regularModuleAction G C
  let := regularModuleMonoidalAction G C
  let F := (recoveryEquivariant G C).toModuleFunctor
  let H := a.moduleComparison.toModuleFunctor
  let : F.toFunctor.Monoidal := (inferInstance : (EquivariantObject.recovery G C).functor.Monoidal)
  let : H.toFunctor.Monoidal := (inferInstance : a.regularBaseChange.functor.Monoidal)
  exact lineatorIso_comp_monoidal F H g (recovery_equivariant_monoidal G C g)
    (a.regularBaseChange.lineator_monoidal (ρ) (σ) a.regularBaseChange_intertwines g)


end CatLib.EquivariantObject.RepFrame
