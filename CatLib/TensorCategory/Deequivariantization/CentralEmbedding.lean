/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:32:47 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.RegularFrame
public import CatLib.TensorCategory.Deequivariantization.CentralVectors
public import CatLib.TensorCategory.Equivariantization.RepFrame
public import CatLib.CategoryTheory.Monoidal.LinearDescent

/-! # Central descent identifies the distinguished copy of `Rep(G)`

A braided functor `J : Repₖ(G) ⥤ Z(C)` determines an algebra `A = J(kᴳ)` in
the center. Under descent `C ≃ (C_A)ᴳ`, every `J(V)` becomes the copower
`V ⊗ 𝟙` with the original group action and the unit half-braiding on
each column. Thus descent intertwines `J` with any realization of the
canonical central representation functor, up to monoidal natural isomorphism.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped CentralMonObj TensorProduct
set_option backward.isDefEq.respectTransparency false

namespace EquivariantObject
variable {G D : Type*} [Group G] [Category* D] [MonoidalCategory D]
  [CategoricalGroupAction G D] [MonoidalGroupAction G D]

/-- The unit crossing on a given column can be tested on an essentially
surjective family of equivariant objects, also when the column itself
is only a map in the underlying category. -/
theorem vector_central_of_essSurj {C : Type*} [Category* C]
    (F : C ⥤ EquivariantObject G D) [F.EssSurj] (Z : Center (EquivariantObject G D))
    (s : 𝟙_ D ⟶ Z.1.obj)
    (h : ∀ Y : C, s ▷ (F.obj Y).obj ≫ ((Z.2.β (F.obj Y)).hom).hom =
      (λ_ (F.obj Y).obj).hom ≫ (ρ_ (F.obj Y).obj).inv ≫ (F.obj Y).obj ◁ s)
    (X : EquivariantObject G D) :
    s ▷ X.obj ≫ ((Z.2.β X).hom).hom = (λ_ X.obj).hom ≫ (ρ_ X.obj).inv ≫ X.obj ◁ s := by
  let e := F.objObjPreimageIso X
  let Y := F.obj (F.objPreimage X)
  have n : (Z.1.obj ◁ e.hom.hom) ≫ ((Z.2.β X).hom).hom =
      ((Z.2.β Y).hom).hom ≫ e.hom.hom ▷ Z.1.obj := by
    have q := congrArg Hom.hom (Z.2.naturality e.hom)
    change (𝟙 Z.1.obj ⊗ₘ e.hom.hom) ≫ _ = _ ≫ (e.hom.hom ⊗ₘ 𝟙 Z.1.obj) at q
    rwa [id_tensorHom, tensorHom_id] at q
  let : IsIso e.hom.hom := inferInstanceAs (IsIso ((forget G D).map e.hom))
  apply (cancel_epi ((𝟙_ D) ◁ e.hom.hom)).mp
  rw [whisker_exchange_assoc s e.hom.hom, n, ← Category.assoc, h, Category.assoc,
    Category.assoc, whisker_exchange, leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc e.hom.hom]

end EquivariantObject

namespace CentralMonObj
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
    (A : C) [MonObj A] [CentralMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The tensor product over `A` is additive in each argument since the
forgetful tensorator `M ⊗ N ⟶ M ⊗_A N` is an epimorphism. -/
theorem monoidalPreadditive : MonoidalPreadditive (RightModules A) := by
  let (X Y : RightModules A) : Epi (μ (rightModuleMonad A).forget X Y) := by
    rw [forget_tensorator]; infer_instance
  exact monoidalPreadditiveOfEpiTensorators (rightModuleMonad A).forget

end CentralMonObj

namespace Deequivariantization
open FiniteGroupRepresentations GaloisAlgebra EquivariantObject

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {C : Type*} [Category* C]
  [MonoidalCategory C] (J : FDRep k G ⥤ Center C) [J.Braided]

local notation "U" => (J ⋙ Center.forget C)
local notation "A" => Mon.X (functionAlgebra k G)
local notation "R" => Mon.X (algebra (U))
local notation "L" => Monad.free (rightModuleMonad (R))
local notation "t" => mapAction (U) (functionAlgebra k G) (rightTranslation k G)

/-- Each column is a morphism `J(A) ⟶ J(V) ⊗ J(A)` in the center. -/
theorem moduleColumn_central (V : FDRep k G) (v : V) (Y : C) :
    letI := centralStructure J
    (moduleColumn (U) V v).f ▷ Y ≫ (RelativeHalfBraiding.crossProduct
      ((J.obj V).2.β Y) ((CentralMonObj.crossing (R)).β Y)).hom =
      ((CentralMonObj.crossing (R)).β Y).hom ≫ Y ◁ (moduleColumn (U) V v).f := by
  let := centralStructure J
  have e : (moduleColumn (U) V v).f = (J.map (column V v) ≫ δ J V (A)).f := by
    change (J.map (column V v)).f ≫ (δ J V (A)).f ≫ 𝟙 _ = _
    rw [Category.comp_id]
    rfl
  rw [e]
  exact (J.map (column V v) ≫ δ J V (A)).comm Y

variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C]
  [MonoidalLinear k C] [NeZero (Fintype.card G : k)] [J.Additive]

local notation "Q" => CategoryTheory.Equivalence.functor (centralRecovery J)
local notation "K" => (J ⋙ FusionCenter.mapEquivalence (Q))

/-- The image of `J` under the center functor of the descent equivalence
has the trivial half-braiding on each vector. -/
theorem recovery_column_crossing (V : FDRep k G) (v : V) :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    ∀ X : Equivariant (U),
      moduleColumn (U) V v ▷ X.obj ≫ ((((K).obj V).2.β X).hom).hom =
        (λ_ X.obj).hom ≫ (ρ_ X.obj).inv ≫ X.obj ◁ moduleColumn (U) V v := by
  let := centralStructure J
  let := action (U)
  let := tensorAction J
  let := centralRecoveryMonoidal J
  apply vector_central_of_essSurj (Q) ((K).obj V) (moduleColumn (U) V v)
  intro Y
  change _ ≫ ((RelativeCenter.extendedCrossing (Q)
    (RelativeHalfBraiding.ofTensorFunctor (Q) (J.obj V))).hom.app ((Q).obj Y)).hom = _
  rw [RelativeCenter.extendedCrossing_image]
  have hδ (X Z : C) : (δ (Q) X Z).hom = δ (L) X Z := by
    apply (cancel_epi (μ (L) X Z)).mp
    rw [μ_δ]
    exact congrArg EquivariantObject.Hom.hom (μ_δ (Q) X Z)
  change _ ≫ (μ (L) _ _ ≫ (L).map ((J.obj V).2.β Y).hom ≫
    (δ (Q) Y (J.obj V).1).hom) = _
  erw [hδ]
  exact CentralMonObj.vector_central (R) (J.obj V) (moduleColumn (U) V v)
    (moduleColumn_central J V v) Y

/-- The simultaneous action by right translation sends the column of `v`
to the column of `ρ(g)v`. This equality takes place in the module category. -/
theorem recovery_column_action (V : FDRep k G) (g : G) (v : V) :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    EquivariantObject.translate g (𝟙_ (Equivariant (U))) ((Q).obj ((U).obj V))
      (moduleColumn (U) V v) = moduleColumn (U) V (V.ρ g v) := by
  let := centralStructure J
  let := action (U)
  let := tensorAction J
  apply Monad.Algebra.Hom.ext
  change actHom (algebra (U)) (t) g⁻¹ ≫ (moduleColumn (U) V v).f ≫
      (U).obj V ◁ (U).map (FiniteGroupRepresentations.translate k G g) = _
  rw [moduleColumn_translate]
  change actHom (algebra (U)) (t) g⁻¹ ≫ actHom (algebra (U)) (t) g ≫ _ = _
  rw [actHom_comp_assoc, mul_inv_cancel, actHom_one, Category.id_comp]

/-- The descent tensorator carries `sᵥ ⊗ s_w` to `s_(v ⊗ w)`. -/
theorem recovery_column_tensor (V W : FDRep k G) (v : V) (w : W) :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    (λ_ (𝟙_ (Modules (U)))).inv ≫ (moduleColumn (U) V v ⊗ₘ moduleColumn (U) W w) ≫
      (μ (K) V W).f.hom = moduleColumn (U) (V ⊗ W) (v ⊗ₜ[k] w) := by
  let := centralStructure J
  let := action (U)
  let := tensorAction J
  let := centralRecoveryMonoidal J
  let s : 𝟙_ (Modules (U)) ⟶ (L).obj ((U).obj V) := moduleColumn (U) V v
  let p : 𝟙_ (Modules (U)) ⟶ (L).obj ((U).obj W) := moduleColumn (U) W w
  change (λ_ (𝟙_ (Modules (U)))).inv ≫ (s ⊗ₘ p) ≫
    (𝟙 _ ≫ μ (L) ((U).obj V) ((U).obj W)) ≫ (L).map (μ J V W).f = _
  rw [Category.id_comp, MonoidalCategory.tensorHom_def, unitors_inv_equal, Category.assoc, ← rightUnitor_inv_naturality_assoc]
  apply Monad.Algebra.Hom.ext
  have e := CentralMonObj.free_tensor_vector (R) ((U).obj V) ((U).obj W) p
  rw [← Category.assoc ((L).obj ((U).obj V) ◁ p), ← Category.assoc (ρ_ _).inv]
  change s.f ≫ ((ρ_ ((L).obj ((U).obj V))).inv ≫ (L).obj ((U).obj V) ◁ p ≫
    μ (L) ((U).obj V) ((U).obj W)).f ≫ (μ J V W).f ▷ (R) = _
  rw [e, moduleColumn_tensor]
  change _ = s.f ≫ (U).obj V ◁ p.f ≫ (α_ _ _ _).inv ≫ (𝟙 _ ≫ (μ J V W).f) ▷ (R)
  rw [Category.id_comp, Category.assoc]

/-- The tensor unit comparison is the column of `1 : k`. -/
theorem recovery_column_unit :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    moduleColumn (U) (𝟙_ (FDRep k G)) (1 : k) = (ε (K)).f.hom := by
  let := centralStructure J
  let := action (U)
  let := tensorAction J
  let := centralRecoveryMonoidal J
  have h : (ε (L)).f = (λ_ (R)).inv := by
    have e := congrArg Monad.Algebra.Hom.f (ε_η (L))
    rw [CentralMonObj.free_η] at e
    apply (cancel_mono (λ_ (R)).hom).mp
    rw [Iso.inv_hom_id]
    exact e
  apply Monad.Algebra.Hom.ext
  change _ = ((𝟙 _ ≫ ε (L)) ≫ (L).map (ε J).f).f
  rw [Category.id_comp, moduleColumn_unit]
  change (λ_ (R)).inv ≫ (𝟙 _ ≫ (ε J).f) ▷ (R) = (ε (L)).f ≫ (ε J).f ▷ (R)
  rw [h, Category.id_comp]

variable [J.Linear k]

/-- The actual transport `J ⋙ Z(descent)` realizes `V ↦ V ⊗ 𝟙` in the
center of the equivariantization. Its action, tensor and crossing are
fixed by the columns `δₓ ↦ ρ(x)v ⊗ δₓ`. -/
def recoveryRepFrame :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    RepFrame (K) := by
  letI := centralStructure J
  letI := action (U)
  letI := tensorAction J
  letI := centralRecoveryMonoidal J
  exact {
    ι := fun V => moduleColumns (U) V
    π := moduleRow (U)
    pair := fun V => moduleColumn_row (U) V
    total := fun V {_} b => sum_moduleRow_column (U) V b
    action := recovery_column_action J
    naturality := fun f v => moduleColumn_natural (U) _ f v
    unit := recovery_column_unit J
    tensor := recovery_column_tensor J
    central := recovery_column_crossing J }

/-- **Descent over `Rep(G)`.** For any model `H` of the canonical central
embedding, descent identifies the specified `J` with `H` by a monoidal
natural isomorphism in the Drinfeld center. -/
theorem centralRecovery_over :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    ∀ (H : FDRep k G ⥤ Center (Equivariant (U))) [H.Monoidal], RepFrame H →
      ∃ e : (K) ≅ H, e.hom.IsMonoidal := by
  let := centralStructure J
  let := action (U)
  let := tensorAction J
  let := centralRecoveryMonoidal J
  let := CentralMonObj.monoidalPreadditive (R)
  intro H _ b
  exact ⟨(recoveryRepFrame J).iso b, inferInstance⟩

end Deequivariantization
end CatLib
