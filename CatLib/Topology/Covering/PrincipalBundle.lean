/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R578.
-/
module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Principal bundles with discrete structure group

The fields of finite gauge theory are the principal `Γ`-bundles over a space `X`, for a
finite group `Γ`: regular covering spaces of `X` with group `Γ`.  This file defines

* `FiniteGauge.PrincipalBundle Γ X`, a total space with a right action of `Γ` whose quotient
  map onto `X` is a covering (Mathlib's `IsQuotientCoveringMap`);
* `FiniteGauge.PrincipalBundle.Hom`, the maps of bundles over the identity of `X`;
* the category they form.
-/

universe u v

namespace CatLib.FiniteGauge

open CategoryTheory

/-- A principal `Γ`-bundle over the space `X`, the group `Γ` being discrete: a space
`TotalSpace` with a right action of `Γ`, written as an action of the opposite group `Γᵐᵒᵖ`,
and a map `proj` onto `X` which is the quotient by that action in the sense of Mathlib's
`IsQuotientCoveringMap`: `proj` is a quotient map, every group element acts continuously, two
points have the same image exactly when they lie in one orbit, and every point has a
neighbourhood that meets none of its translates by elements other than `1`.  The last
condition makes the action free and `proj` a regular covering with group `Γ`.

See more: freed-quinn-finite-gauge-group p.4
Convention: bundles are topological (any base space, total space a topological space, no smoothness), which over a manifold and for finite `Γ` gives back free actions with quotient the base. -/
structure PrincipalBundle (Γ : Type v) [Group Γ] (X : Type u) [TopologicalSpace X] where
  /-- The total space of the bundle. -/
  TotalSpace : Type (max u v)
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace TotalSpace]
  /-- The right action of the structure group on the total space. -/
  [mulAction : MulAction Γᵐᵒᵖ TotalSpace]
  /-- The projection onto the base. -/
  proj : TotalSpace → X
  /-- The projection is the quotient by a free, properly discontinuous action. -/
  isQuotientCoveringMap : IsQuotientCoveringMap proj Γᵐᵒᵖ

namespace PrincipalBundle

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

instance instTopologicalSpaceTotalSpace (P : PrincipalBundle Γ X) :
    TopologicalSpace P.TotalSpace :=
  P.topologicalSpace

instance instMulActionTotalSpace (P : PrincipalBundle Γ X) : MulAction Γᵐᵒᵖ P.TotalSpace :=
  P.mulAction

/-- A morphism from the principal `Γ`-bundle `P` to the principal `Γ`-bundle `Q` over the same
base: a continuous map of total spaces which commutes with the action of `Γ` and induces the
identity on the base.

See more: freed-quinn-finite-gauge-group p.4
Convention: bundles being topological, a morphism is a continuous map where the source says smooth; a continuous map of covering spaces of a manifold over the identity is smooth for the smooth structures lifted from the base, so over manifolds the morphisms are the same. -/
@[ext]
structure Hom (P Q : PrincipalBundle Γ X) where
  /-- The map of total spaces. -/
  toFun : P.TotalSpace → Q.TotalSpace
  /-- The map is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The map commutes with the action of the structure group. -/
  map_smul' : ∀ (g : Γᵐᵒᵖ) (p : P.TotalSpace), toFun (g • p) = g • toFun p
  /-- The map covers the identity of the base. -/
  proj_toFun : ∀ p : P.TotalSpace, Q.proj (toFun p) = P.proj p

/-- Principal `Γ`-bundles over `X` and their morphisms form a category. -/
instance category : Category (PrincipalBundle Γ X) where
  Hom P Q := P.Hom Q
  id P := ⟨id, continuous_id, fun _ _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.continuous_toFun.comp f.continuous_toFun,
    fun a p => by simp only [Function.comp_apply, f.map_smul', g.map_smul'],
    fun p => by simp only [Function.comp_apply, g.proj_toFun, f.proj_toFun]⟩

/-- The holonomy, or monodromy, homomorphism of the principal `Γ`-bundle `P` at a point `e` of
its fibre over the point `x` of the base: a homomorphism from the fundamental group of the base
at `x` to the structure group `Γ`.  A loop at `x` has exactly one lift to the total space that
starts at `e`; this lift ends in the fibre over `x`, hence at `e` moved by exactly one element
`h` of `Γ`, and the homomorphism sends the class of the loop to `h`.  The group `Γ` is any group,
with the discrete topology, and the base is any space.  The value is Mathlib's
`IsQuotientCoveringMap.fundamentalGroupToMulOpposite` for the action of `Γᵐᵒᵖ` on the total
space, whose values lie in `Γᵐᵒᵖᵐᵒᵖ`, read in `Γ`.

See more: standard textbooks
See more: freed-quinn-finite-gauge-group p.4
See more: freed-quinn-finite-gauge-group p.5
Convention: taken at a point `e` of the fibre over the base point, the choice behind the source's "up to conjugation"; the structure group acts on the right and `e · h` is the end of the lift from `e`; a homomorphism for Mathlib's product of classes of loops, which runs its right factor first. -/
noncomputable def holonomy (P : PrincipalBundle Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    FundamentalGroup X x →* Γ :=
  (MulEquiv.opOp Γ).symm.toMonoidHom.comp
    (P.isQuotientCoveringMap.fundamentalGroupToMulOpposite e)

end PrincipalBundle

end CatLib.FiniteGauge
