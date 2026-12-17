/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:44:54 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneHom
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! # Detecting objects of the Deligne product by exterior products

For each `Z` we use the covariant right exact functor
`Y ↦ Homₖ(Hom(Y,Z), Hom(Z,Z))`. Taking values in the space of endomorphisms
lets this argument work when the field and the Hom spaces live in different
universes. The identity linear map detects the identity of `Z`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v w t l
variable {k : Type l} [Field k]
    {C : Type u} {D : Type w} {E : Type t} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]

namespace DeligneTensorProduct

variable (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
local notation "J" => ObjectProperty.FullSubcategory.obj (DeligneTensorProduct.tensor T)


/-- Every vector space is injective, by splitting linear embeddings. -/
theorem vector_injective (M : ModuleCat.{v} k) : Injective M := by
  constructor
  intro A B g f hf
  obtain ⟨r, hr⟩ := f.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
  refine ⟨ModuleCat.ofHom (g.hom.comp r), ModuleCat.hom_ext ?_⟩
  change g.hom.comp (r.comp f.hom) = g.hom
  rw [hr, LinearMap.comp_id]

/-- The dual Hom probe is right exact and linear over an arbitrary field. -/
def dualHomProbe (Z : E) : RightExactLinearFunctor k E (ModuleCat.{v} k) := by
  let H := (linearYoneda k E).obj Z
  let V := ModuleCat.of k (Z ⟶ Z)
  let L := (linearYoneda k (ModuleCat.{v} k)).obj V
  let : PreservesFiniteLimits (H ⋙ forget (ModuleCat.{v} k)) :=
    inferInstanceAs (PreservesFiniteLimits (yoneda.obj Z))
  let : PreservesFiniteLimits H :=
    preservesFiniteLimits_of_reflects_of_preserves H (forget (ModuleCat.{v} k))
  let := preservesFiniteColimits_rightOp H
  let (M : (ModuleCat.{v} k)ᵒᵖ) : Projective M :=
    Injective.injective_iff_projective_op.mp (vector_injective M.unop)
  let : PreservesFiniteColimits L := (exact_of_all_projective L).2
  let : H.rightOp.Linear k := { map_smul f r := Quiver.Hom.unop_inj (H.map_smul r f.op) }
  exact ⟨H.rightOp ⋙ L, inferInstanceAs (PreservesFiniteColimits (H.rightOp ⋙ L)),
    inferInstanceAs ((H.rightOp ⋙ L).Linear k)⟩

/-- The probe vanishes at an object which has no arrows to `Z`. -/
theorem probe_isZero {Z X : E} (h : ∀ f : X ⟶ Z, f = 0) :
    IsZero ((dualHomProbe (k := k) Z).obj.obj X) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro f g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  rw [h v, map_zero, map_zero]

/-- The probe at `Z` itself detects its identity arrow. -/
theorem isZero_of_probe {Z : E} (hz : IsZero ((dualHomProbe (k := k) Z).obj.obj Z)) :
    IsZero Z := by
  let V := ModuleCat.of k (Z ⟶ Z)
  let : Subsingleton ((dualHomProbe (k := k) Z).obj.obj Z) :=
    ModuleCat.isZero_iff_subsingleton.mp hz
  have eq : (𝟙 V : V ⟶ V) = 0 := @Subsingleton.elim ((dualHomProbe (k := k) Z).obj.obj Z) _ _ _
  exact (IsZero.iff_id_eq_zero Z).mpr (congrArg (fun a : V ⟶ V => a.hom (𝟙 Z)) eq)

/-- In any abelian model of the Deligne product the exterior products
jointly detect nonzero target objects. -/
theorem isZero_of_hom_from_exterior {Z : E} (h : ∀ (P : C) (Q : D) (f : (J).obj (P, Q) ⟶ Z), f = 0) :
    IsZero Z := by
  let F := dualHomProbe (k := k) Z
  have eq : (𝟙 F : F ⟶ F) = 0 := by
    apply (T.equivalence (A := ModuleCat.{v} k)).functor.map_injective
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    exact (probe_isZero (k := k) (h X.1 X.2)).eq_of_src _ _
  apply isZero_of_probe (k := k)
  apply (IsZero.iff_id_eq_zero _).mpr
  exact congrArg (fun t : F ⟶ F => t.hom.app Z) eq

end DeligneTensorProduct
end CatLib
