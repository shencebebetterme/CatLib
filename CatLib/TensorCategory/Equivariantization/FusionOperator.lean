/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:10:02 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.InertiaIsos
public import CatLib.TensorCategory.Equivariantization.TensorChannel
public import CatLib.RepresentationTheory.Projective.TensorProduct

/-! # The projective representation on a three-point space

Burciu–Natale, Proposition 3.6. On any common subgroup of the three inertia
groups, the factor set on `U ⟶ V ⊗ W` is `αU * αV⁻¹ * αW⁻¹`. Tensoring
with the two multiplicity representations leaves the factor set `αU`.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory MonoidalCategory StabilizerLift
open Functor.OplaxMonoidal Functor.LaxMonoidal Functor.Monoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

section Coherence
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
  [MonoidalCategory C] [MonoidalGroupAction G C]

/-- The tensor comparisons for successive actions compose via the group
multiplication comparison. -/
@[reassoc] theorem mulIso_tensor (g h : G) (V W : C) :
    (act C g).map (δ (act C h) V W) ≫
      δ (act C g) _ _ ≫ ((mulIso C g h).hom.app V ⊗ₘ (mulIso C g h).hom.app W) =
    (mulIso C g h).hom.app (V ⊗ W) ≫ δ (act C (g*h)) V W := by
  rw [← Category.assoc, ← comp_δ]
  apply (cancel_epi (μ (act C h ⋙ act C g) V W)).mp
  rw [μ_δ_assoc, ← Category.assoc, NatTrans.IsMonoidal.tensor, Category.assoc, μ_δ,
    Category.comp_id]

/-- Removing the identity action commutes with the tensor comparison. -/
theorem oneIso_tensor (G : Type*) [Group G] [CategoricalGroupAction G C]
    [MonoidalGroupAction G C] (V W : C) :
    δ (act C (1 : G)) V W ≫ ((oneIso G C).hom.app V ⊗ₘ (oneIso G C).hom.app W) =
      (oneIso G C).hom.app (V ⊗ W) := by
  apply (cancel_epi (μ (act C (1 : G)) V W)).mp
  rw [μ_δ_assoc, NatTrans.IsMonoidal.tensor, id_μ, Category.comp_id]

end Coherence

namespace InertiaIsos
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {G C : Type*} [Group G] [Category.{u} C]
  [CategoricalGroupAction G C] [Abelian C] [Linear k C] [LocallyFinite k C]
  [∀ g : G, (act C g).Linear k] {U V W : C} [Simple U] [Simple V] [Simple W]
  (u : InertiaIsos G U) (v : InertiaIsos G V) (w : InertiaIsos G W)
  {T : Subgroup G} (hu : T ≤ simpleStabilizer G U) (hv : T ≤ simpleStabilizer G V)
  (hw : T ≤ simpleStabilizer G W)

/-- Restrict the factor set to a subgroup of the inertia group. -/
def restrictedFactor (g h : T) : kˣ :=
  u.factor k (Subgroup.inclusion hu g) (Subgroup.inclusion hu h)

/-- The projective multiplicity representation on `U ⟶ A.obj` restricted to `T`. -/
def restrictedMultiplicity (A : EquivariantObject G C) :
    ProjectiveRep (u.restrictedFactor k hu) :=
  (projectiveMultiplicity (u.lifts k) (u.lifts_one k) A).pullback (Subgroup.inclusion hu)

variable [MonoidalCategory C] [MonoidalGroupAction G C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The factor on the three-point space, with the two outgoing factors inverted. -/
def fusionFactor (g h : T) : kˣ :=
  u.restrictedFactor k hu g h * (v.restrictedFactor k hv g h)⁻¹ *
    (w.restrictedFactor k hw g h)⁻¹

/-- The operator in (3.5) on the common stabilizer. -/
def fusionOperator (g : T) : Module.End k (U ⟶ V ⊗ W) :=
  transportFusion k g.val (u.c (Subgroup.inclusion hu g))
    (v.c (Subgroup.inclusion hv g)) (w.c (Subgroup.inclusion hw g))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [LocallyFinite k C] [IsAlgClosed k] in
theorem fusionOperator_one : fusionOperator k u v w hu hv hw 1 = 1 := by
  apply LinearMap.ext
  intro f
  change transportFusion k (1 : G) (u.c 1) (v.c 1) (w.c 1) f = f
  rw [u.unit, v.unit, w.unit, transportFusion_apply]
  change (oneIso G C).inv.app U ≫ (act C (1 : G)).map f ≫
    δ (act C (1 : G)) V W ≫ ((oneIso G C).hom.app V ⊗ₘ (oneIso G C).hom.app W) = _
  rw [oneIso_tensor, (oneIso G C).hom.naturality, Iso.inv_hom_id_app_assoc]
  rfl

set_option maxHeartbeats 800000 in
theorem fusionOperator_mul (g h : T) (f : U ⟶ V ⊗ W) :
    fusionOperator k u v w hu hv hw g (fusionOperator k u v w hu hv hw h f) =
      (fusionFactor k u v w hu hv hw g h : k) • fusionOperator k u v w hu hv hw (g*h) f := by
  let a := Subgroup.inclusion hu
  let b := Subgroup.inclusion hv
  let d := Subgroup.inclusion hw
  have ea : (u.c (a g)).inv ≫ (act C g.val).map (u.c (a h)).inv ≫
      (mulIso C g.val h.val).hom.app U =
      (u.restrictedFactor k hu g h : k) • (u.c (a (g*h))).inv :=
    u.mul_inv k (a g) (a h)
  have eb : (act C g.val).map (v.c (b h)).hom ≫ (v.c (b g)).hom =
      (↑((v.restrictedFactor k hv g h)⁻¹) : k) •
        ((mulIso C g.val h.val).hom.app V ≫ (v.c (b (g*h))).hom) :=
    v.mul_hom k (b g) (b h)
  have ed : (act C g.val).map (w.c (d h)).hom ≫ (w.c (d g)).hom =
      (↑((w.restrictedFactor k hw g h)⁻¹) : k) •
        ((mulIso C g.val h.val).hom.app W ≫ (w.c (d (g*h))).hom) :=
    w.mul_hom k (d g) (d h)
  simp only [fusionOperator, transportFusion_apply, Functor.map_comp, Category.assoc]
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom, eb, ed]
  have scale_tensor {X Y Z R : C} (r s : k) (m : X ⟶ Y) (n : Z ⟶ R) :
      (r • m) ⊗ₘ (s • n) = r • s • (m ⊗ₘ n) := by
    change tensorHomLinear₂ k X Y Z R (r • m) (s • n) = _
    rw [map_smul (tensorHomLinear₂ k X Y Z R), LinearMap.smul_apply, map_smul]
    rfl
  rw [scale_tensor, ← tensorHom_comp_tensorHom]
  simp only [Linear.comp_smul]
  erw [mulIso_tensor_assoc, (mulIso C g.val h.val).hom.naturality_assoc f,
    ← Category.assoc ((act C g.val).map (u.c (a h)).inv), ← Category.assoc, ea]
  simp only [Linear.smul_comp, smul_smul, fusionFactor, Units.val_mul]
  rw [← mul_assoc, mul_comm _ (u.restrictedFactor k hu g h : k), ← mul_assoc]
  rfl

/-- Proposition 3.6, the projective representation `τ` on the actual
space of arrows into the tensor product. -/
def fusionRepresentation : ProjectiveRep (fusionFactor k u v w hu hv hw) where
  V := ModuleCat.of k (U ⟶ V ⊗ W)
  ρ := fusionOperator k u v w hu hv hw
  ρ_one := fusionOperator_one k u v w hu hv hw
  ρ_mul g h := LinearMap.ext (fusionOperator_mul k u v w hu hv hw g h)

/-- The local tensor product of the two multiplicity representations with
`τ` has exactly the multiplier of the source. -/
def channelRepresentation (B D : EquivariantObject G C) :
    ProjectiveRep (u.restrictedFactor k hu) :=
  ((v.restrictedMultiplicity k hv B).tprod (w.restrictedMultiplicity k hw D)).tensorWithFactor
    (fusionRepresentation k u v w hu hv hw) (by
      intro g h
      change (_ * _) * (_ * _⁻¹ * _⁻¹) = _
      rw [mul_assoc (u.restrictedFactor k hu g h), ← _root_.mul_inv, mul_comm, inv_mul_cancel_right])

/-- The action just constructed is the diagonal action on each of the
three factors, with the prescribed choices of comparison arrows. -/
theorem channelRepresentation_apply (B D : EquivariantObject G C) (g : T)
    (x : Semisimple.TensorChannel k U B.obj D.obj V W) :
    (channelRepresentation k u v w hu hv hw B D).ρ g x =
      transportChannel k B D (u.lifts k (Subgroup.inclusion hu g))
        (v.c (Subgroup.inclusion hv g)) (w.c (Subgroup.inclusion hw g)) x := rfl

end InertiaIsos
end CatLib.CategoricalGroupAction
