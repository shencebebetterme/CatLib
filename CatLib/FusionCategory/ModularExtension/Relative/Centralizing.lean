/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Mext.CanonicalAlgebraHom
public import CatLib.FusionCategory.ModularExtension.Sixteen.DiagonalBoson
public import CatLib.TensorCategory.CentralizeSum

@[expose] public section
open CatLib
/-!
# Objects that centralize the canonical algebra

Let `L` be the canonical algebra of a braided fusion category `B` with functors `ι₁` and `ι₂` to
`M₁` and `M₂`, in the Deligne product of `M₁`, with the reverse braiding, and `M₂`.

* `CatLib.TensorCategory.canonicalAlgebra.centralize_fst`: the object `T (X, 𝟙)` centralizes `L` when `X`
  centralizes the image of `ι₁`.
* `CatLib.TensorCategory.canonicalAlgebra.centralize_snd`: the object `T (𝟙, Y)` centralizes `L` when `Y`
  centralizes the image of `ι₂`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v₁ v u₁ u₂ u₃ u₄

namespace CatLib.TensorCategory.canonicalAlgebra

open CanonicalAlgebra

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [RightRigidCategory B] [AdmitsFusion ℂ B]
  {M₁ : Type u₂} [Category.{v} M₁] [MonoidalCategory M₁] [BraidedCategory M₁]
  {M₂ : Type u₃} [Category.{v} M₂] [MonoidalCategory M₂] [BraidedCategory M₂]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [MonoidalCategory P] [BraidedCategory P]
  [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι₁ : B ⥤ M₁) (ι₂ : B ⥤ M₂) {T : RevBraided M₁ × M₂ ⥤ P} [T.Monoidal]

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

omit [MonoidalCategory M₁] [BraidedCategory M₁] [MonoidalCategory M₂] [BraidedCategory M₂]
  [T.Monoidal] in
/-- An object centralizes the canonical algebra when it centralizes the objects `T (ι₁ x, ι₂ y)`. -/
theorem centralize_of_forall {X : P}
    (h : ∀ x y : B, Centralizes X (T.obj ((RevBraided.toRev ι₁).obj x, ι₂.obj y))) :
    Centralizes X (canonicalAlgebra ι₁ ι₂ T) := by
  refine (Centralizes.of_sum_comp_eq_id
    (fun c => prj (pairFunctor ι₁ ι₂ T) (fun c : SimpleClass B => c.rep) (fun c => (c.rep)ᘁ) c)
    (fun c => inj (pairFunctor ι₁ ι₂ T) (fun c : SimpleClass B => c.rep) (fun c => (c.rep)ᘁ) c)
    (prj_inj_total _ _ _) fun c => ?_).symm
  exact (h _ _).symm

variable (hb : IsProdBraided T)

include hb

/-- The objects `T (X, 𝟙)` that centralize the canonical algebra. -/
theorem centralize_fst {X : RevBraided M₁} (h : ∀ b, Centralizes X ((RevBraided.toRev ι₁).obj b)) :
    Centralizes ((fstFunctor T).obj X) (canonicalAlgebra ι₁ ι₂ T) :=
  centralize_of_forall ι₁ ι₂ fun x _ => hb.centralize_obj_obj (h x) (Centralizes.unit_left _)

/-- The objects `T (𝟙, Y)` that centralize the canonical algebra. -/
theorem centralize_snd {Y : M₂} (h : ∀ b, Centralizes Y (ι₂.obj b)) :
    Centralizes ((sndFunctor T).obj Y) (canonicalAlgebra ι₁ ι₂ T) :=
  centralize_of_forall ι₁ ι₂ fun _ y => hb.centralize_obj_obj (Centralizes.unit_left _) (h y)

end CatLib.TensorCategory.canonicalAlgebra
