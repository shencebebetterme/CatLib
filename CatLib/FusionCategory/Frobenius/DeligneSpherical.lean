/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:09:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DelignePivot
public import CatLib.CategoryTheory.Abelian.DeligneSimple
public import CatLib.TensorCategory.Pivotal.SphericalTrace

/-! # Sphericity on the reverse and the Deligne product

The dual of an exterior pair is isomorphic to the pair of duals.
Sphericity on exterior pairs then extends by semisimplicity.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter PivotalTransport
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

universe l v
variable (k : Type l) [Field k] {C D E : Type*}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

attribute [local instance] FusionCategory.reverseTensor

include k in
theorem reversePivotal_spherical (p : PivotalStructure C) (hs : p.IsSpherical) :
    (reversePivotal p).IsSpherical := by
  rintro ⟨X⟩
  let e : ((mop X)ᘁ : Cᴹᵒᵖ) ≅ mop (Xᘁ : C) := (reverse (paired p X)).firstIso
  refine Eq.trans ?_ (pivotalDimension_iso (reversePivotal p) e).symm
  apply (TensorCategory.unitEndEquiv (C := Cᴹᵒᵖ) (k := k)).symm.injective
  change pivotalDimension k (reversePivotal p) (mop X) =
    pivotalDimension k (reversePivotal p) (mop (Xᘁ : C))
  rw [pivotalDimension_reverse, pivotalDimension_reverse_of_spherical k p hs]

variable (T : DeligneTensorProduct.{v, max (v+1) l} k C D E)
    [T.tensor.obj.Monoidal] (p : PivotalStructure C) (q : PivotalStructure D)
local notation "J" => T.tensor.obj

private theorem product_pair_spherical (hp : p.IsSpherical) (hq : q.IsSpherical)
    (X : C) (Y : D) :
    (productPivotal k T p q).dim ((J).obj (X,Y)) =
      (productPivotal k T p q).dim (((J).obj (X,Y))ᘁ) := by
  let e : (((J).obj (X,Y))ᘁ : E) ≅ (J).obj (Xᘁ, Yᘁ) :=
    (push (J) (pair (paired p X) (paired q Y))).firstIso
  refine Eq.trans ?_ (pivotalDimension_iso _ e).symm
  apply (TensorCategory.unitEndEquiv (C := E) (k := k)).symm.injective
  change pivotalDimension k (productPivotal k T p q) ((J).obj (X,Y)) =
    pivotalDimension k (productPivotal k T p q) ((J).obj (Xᘁ, Yᘁ))
  rw [pivotalDimension_product, pivotalDimension_product]
  exact congrArg₂ (· * ·)
    (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hp X))
    (congrArg (TensorCategory.unitEndEquiv (k := k) (C := D)).symm (hq Y))

variable [IsAlgClosed k]

/-- The product of two spherical pivotal structures is spherical. -/
theorem productPivotal_spherical (hp : p.IsSpherical) (hq : q.IsSpherical) :
    (productPivotal k T p q).IsSpherical := by
  let r := productPivotal k T p q
  apply PivotalStructure.IsTraceSpherical.isSpherical
  apply PivotalStructure.isTraceSpherical_of_simples k
  intro Z _ f
  obtain ⟨X, Y, _, _, ⟨e⟩⟩ := T.exists_iso_simple_pair (split_of_isAlgClosed C k) Z
  have h : r.dim Z = r.dim (Zᘁ : E) :=
    (pivotalDimension_iso r e).symm.trans
      ((product_pair_spherical k T p q hp hq X Y).trans (pivotalDimension_iso r (dualIso e)).symm)
  have dim : r.leftTrace (𝟙 Z) = r.rightTrace (𝟙 Z) := by
    rw [PivotalStructure.leftTrace_id, PivotalStructure.rightTrace_id, h]
  obtain ⟨s, rfl⟩ := endomorphism_simple_eq_smul_id k f
  change r.leftTrace _ = r.rightTrace _
  simpa [PivotalStructure.leftTrace, pivotalEndTrace, leftQuantumTrace,
    PivotalStructure.rightTrace, Linear.smul_comp, Linear.comp_smul] using congrArg (s • ·) dim

theorem delignePivotal_spherical
    (S : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E) [S.tensor.obj.Monoidal]
    (p : PivotalStructure C) (hs : p.IsSpherical) : (delignePivotal k S p).IsSpherical :=
  productPivotal_spherical k S p (reversePivotal p) hs (reversePivotal_spherical k p hs)

end CatLib.Frobenius
