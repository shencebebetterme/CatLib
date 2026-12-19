/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:45:13 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.TranslationBraiding
public import CatLib.FusionCategory.Grading.HallDeequivariantization

/-! # Braided recovery of the source of a transparent quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory Limits MonoidalCategory Category BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

open FiniteGroupRepresentations GaloisAlgebra Functor.LaxMonoidal

/-- A quotient realized as forgetting a braided equivariant structure. -/
def Recovered (k : Type*) [Field k] (G : Type*) [Group G] {C D : Type*} [Category* C]
    [Category* D] [BraidedFusionCategory k C] [BraidedFusionCategory k D]
    (J : C ⥤ D) [J.Braided] : Prop :=
  ∃ (_ : CategoricalGroupAction G D) (_ : TensorGroupAction k G D)
    (_ : IsBraidedGroupAction G D) (e : C ≌ EquivariantObject G D)
    (_ : e.functor.Linear k) (_ : e.functor.Braided)
    (i : e.functor ⋙ EquivariantObject.forget G D ≅ J), i.hom.IsMonoidal

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (F : FDRep k G ⥤ C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (central : ∀ V X, Centralizes X (F.obj V))
set_option quotPrecheck false
local notation "A" => algebra F
local notation "J" => (rightModuleMonad (A).X).free
local notation "tr" => central (functionAlgebra k G).X

@[instance_reducible] def quotientBraided :
    letI := braidedFusion F central
    (J).Braided := by
  let := (functionAlgebra_connectedEtale F).1.1
  exact RightModules.freeBraidedOfTransparent (A).X (tr)

theorem recovered :
    letI := braidedFusion F central
    letI := quotientBraided F central
    Recovered k G (J) := by
  let := braidedFusion F central
  let := (functionAlgebra_connectedEtale F).1.1
  let := RightModules.braidedOfTransparent (A).X (tr)
  let := quotientBraided F central
  let t := mapAction F (functionAlgebra k G) (rightTranslation k G)
  let : CentralMonObj (A).X := RightModules.braidedCentralMonObj (A)
  let : IsCentralAction (A) t := ⟨fun g X => braiding_naturality_left (actHom (A) t g) X⟩
  let : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful F⟩
  let := action F
  let : TensorGroupAction k G (Modules F) := GaloisAlgebra.tensorAction k (A) t
  let : IsBraidedGroupAction G (Modules F) := braided_twists (A) t (tr)
  let e : C ≌ EquivariantObject G (Modules F) := recovery F
  let : e.functor.Braided := comparisonBraided (A) t (tr)
  let : e.functor.Linear k := ⟨fun f r => EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalLinear.smul_whiskerRight r f (A).X))⟩
  let i : e.functor ⋙ EquivariantObject.forget G (Modules F) ≅ (J) := Iso.refl _
  refine ⟨inferInstance,inferInstance,inferInstance,e,inferInstance,inferInstance,i,?_⟩
  constructor
  · change ε (e.functor ⋙ EquivariantObject.forget G (Modules F)) ≫ 𝟙 _ = _
    rw [comp_ε,comp_id]
    change 𝟙 _ ≫ ε (J) = _
    rw [id_comp]
  · intro X Y
    change μ (e.functor ⋙ EquivariantObject.forget G (Modules F)) X Y ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    rw [comp_μ,comp_id,id_tensorHom_id,id_comp]
    change 𝟙 _ ≫ μ (J) X Y = _
    rw [id_comp]

end CatLib.Deequivariantization
