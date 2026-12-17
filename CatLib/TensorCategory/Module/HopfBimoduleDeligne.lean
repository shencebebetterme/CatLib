/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:40:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneHom
public import CatLib.TensorCategory.Module.HopfBimoduleDistinguished
public import CatLib.TensorCategory.Module.HopfBimoduleProduct
public import CatLib.TensorCategory.Module.HopfBimoduleTrace

/-! # The Hopf bimodule theorems for a Deligne product

The universal property supplies both the exterior Hom formula and projectivity
of exterior products of projectives. Here the second factor has the same
underlying category as the first one, with its tensor order reversed.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w l
variable {k : Type l} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteTensorCategory k C] [FiniteTensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))

variable (T : DeligneTensorProduct.{v,max (v+1) l} k C C E)
local notation "J" => ObjectProperty.FullSubcategory.obj (DeligneTensorProduct.tensor T)
variable (e : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ tensor C)

include h e in
/-- EGNO 7.18.9 for any model of the Deligne product carrying the specified
action on the unit. The nonvanishing hypothesis is on the left quantum trace. -/
theorem deligne_semisimple_of_trace (f : H (𝟙_ C) ⟶ ((H (𝟙_ C))ᘁ : E)ᘁ)
    (hf : leftQuantumTrace f ≠ 0) : ∀ X : C, IsFiniteSemisimple X := by
  refine semisimple_of_trace h J e T.homEquiv (fun _ _ _ _ => T.homEquiv_tmul) ?_ f hf
  intro P X Y g hg
  let F := Prod.sectR P C ⋙ J
  let : PreservesFiniteColimits F := (T.tensor.property.2 P).1
  exact F.map_epi g

variable [IsAlgClosed k]
    (mul : ∀ X Y Z W : C, T.tensor.obj.obj (X, Y) ⊗ T.tensor.obj.obj (Z, W) ≅
      T.tensor.obj.obj (X ⊗ Z, W ⊗ Y))
    (μ : (Prod.sectL C (𝟙_ C) ⋙ T.tensor.obj).prod (Prod.sectL C (𝟙_ C) ⋙ T.tensor.obj) ⋙
      tensor E ≅ tensor C ⋙ Prod.sectL C (𝟙_ C) ⋙ T.tensor.obj)
    (ε : 𝟙_ E ≅ T.tensor.obj.obj (𝟙_ C, 𝟙_ C))

include h e mul μ ε in
/-- EGNO 7.18.7 for any object satisfying the underlying isomorphism (7.59). -/
theorem deligne_iso_dual_of_distinguished {R D : C} (hR : IsDistinguishedObject R)
    (a : H D ≅ (H (𝟙_ C))ᘁ) : Nonempty (D ≅ (Rᘁ : C)) := by
  let := T.tensor.additiveLeft (𝟙_ C)
  exact iso_dual_of_distinguished h J e T.homEquiv (fun _ _ _ _ => T.homEquiv_tmul)
    (fun P Q _ _ => T.projective P Q) mul (leftQuasiTensor k J e μ ε) hR a

include mul μ ε in
/-- EGNO 7.18.7 for the object of the fundamental theorem of Hopf bimodules. -/
theorem deligne_dualObject_iso (ex : IsExactModuleAction E C) {R : C}
    (hR : IsDistinguishedObject R) : Nonempty (dualObject h ex J e ≅ (Rᘁ : C)) :=
  deligne_iso_dual_of_distinguished h T e mul μ ε hR (dualObjectUnderlying h ex J e)

/-- With a natural comparison for exterior multiplication, both the
objectwise product formula and the left tensorator are consequences of
a single piece of structure. -/
theorem dualObject_iso_of_product
    (m : (J).prod (J) ⋙ tensor E ≅ envelopingProduct C ⋙ J)
    (unit : 𝟙_ E ≅ (J).obj (𝟙_ C, 𝟙_ C)) (ex : IsExactModuleAction E C)
    {R : C} (hR : IsDistinguishedObject R) : Nonempty (dualObject h ex J e ≅ (Rᘁ : C)) :=
  deligne_dualObject_iso h T e (fun X Y Z W => m.app ((X, Y), (Z, W)))
    (leftTensorIso J m) unit ex hR

end CatLib.HopfBimodule
