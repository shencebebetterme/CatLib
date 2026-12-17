/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:26:54 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Basic
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-! # Tensoring projective representations with restricted representations

EGNO 7.4.9. Given a group homomorphism `ι : H →* G`, the tensor product
of an ordinary representation of `G` restricted along `ι` with a projective
representation of `H` has the same Schur multiplier. The associator and
unitor are the standard isomorphisms of vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped TensorProduct MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type u} {G : Type v} {H : Type w} [Field k] [Group G] [Group H]
    {ψ : H → H → kˣ} (ι : H →* G)
    (V W : FDRep k G) (X : ProjectiveRep ψ)

/-- Tensor the restricted representation with the given projective action. -/
def tensor : ProjectiveRep ψ where
  V := V.V.obj ⊗ X.V
  finite := inferInstanceAs (FiniteDimensional k (V ⊗[k] X.V))
  ρ g := TensorProduct.map (V.ρ (ι g)) (X.ρ g)
  ρ_one := by
    refine TensorProduct.ext' fun v x => ?_
    simp
  ρ_mul g h := by
    refine TensorProduct.ext' fun v x => ?_
    change V.ρ (ι g) (V.ρ (ι h) v) ⊗ₜ[k] X.ρ g (X.ρ h x) =
      (ψ g h : k) • (V.ρ (ι (g * h)) v ⊗ₜ[k] X.ρ (g * h) x)
    rw [X.ρ_mul_apply, TensorProduct.tmul_smul, map_mul, map_mul]; rfl

@[simp] theorem tensor_ρ_apply_tmul (h : H) (v : V) (x : X.V) :
    (tensor ι V X).ρ h (v ⊗ₜ[k] x) = V.ρ (ι h) v ⊗ₜ[k] X.ρ h x := rfl

variable {V W X} {Y : ProjectiveRep ψ}

/-- Acting on morphisms is the usual tensor product of the underlying maps. -/
def tensorMap (f : V ⟶ W) (g : X ⟶ Y) : tensor ι V X ⟶ tensor ι W Y where
  hom := f.hom.hom ⊗ₘ g.hom
  comm h t := by
    let p := TensorProduct.map f.hom.hom.hom g.hom.hom
    suffices eq : p ∘ₗ (tensor ι V X).ρ h = (tensor ι W Y).ρ h ∘ₗ p from
      LinearMap.congr_fun eq t
    refine TensorProduct.ext' fun v x => ?_
    have a : f.hom.hom.hom (V.ρ (ι h) v) = W.ρ (ι h) (f.hom.hom.hom v) :=
      LinearMap.congr_fun (congrArg (fun p => p.hom.hom) (f.comm (ι h))) v
    change f.hom.hom.hom (V.ρ (ι h) v) ⊗ₜ[k] g.hom.hom (X.ρ h x) =
      W.ρ (ι h) (f.hom.hom.hom v) ⊗ₜ[k] Y.ρ h (g.hom.hom x)
    rw [a, g.comm]

variable (V W X)

/-- Reassociation preserves the diagonal action on all three factors. -/
def tensorAssoc : tensor ι (V ⊗ W) X ≅ tensor ι V (tensor ι W X) :=
  isoMk (α_ V.V.obj W.V.obj X.V) fun h t => by
    let a := (TensorProduct.assoc k V W X.V).toLinearMap
    suffices eq : a ∘ₗ (tensor ι (V ⊗ W) X).ρ h =
        (tensor ι V (tensor ι W X)).ρ h ∘ₗ a from LinearMap.congr_fun eq t
    exact TensorProduct.ext_threefold fun _ _ _ => rfl

/-- The trivial representation acts by the usual left unitor. -/
def tensorUnit : tensor ι (𝟙_ (FDRep k G)) X ≅ X :=
  isoMk (λ_ X.V) fun h t => by
    let l := (TensorProduct.lid k X.V).toLinearMap
    suffices eq : l ∘ₗ (tensor ι (𝟙_ (FDRep k G)) X).ρ h = X.ρ h ∘ₗ l from
      LinearMap.congr_fun eq t
    exact TensorProduct.ext' fun r x => (map_smul (X.ρ h) r x).symm

/-- Restriction along a homomorphism, followed by the ordinary tensor product.
The module axioms are inherited from the action of vector spaces on themselves. -/
@[instance_reducible] def actionOfHom (ψ : H → H → kˣ) :
    MonoidalLeftAction (FDRep k G) (ProjectiveRep ψ) where
  actionObj := tensor ι
  actionHom f g := tensorMap ι f g
  actionHomLeft f X := tensorMap ι f (𝟙 X)
  actionHomRight V _ _ g := tensorMap ι (𝟙 V) g
  actionAssocIso := tensorAssoc ι
  actionUnitIso := tensorUnit ι
  actionHom_def f g := hom_ext (actionHom_def f.hom.hom g.hom)
  actionHomRight_id V X := hom_ext (actionHomRight_id V.V.obj X.V)
  id_actionHomLeft V X := hom_ext (id_actionHomLeft V.V.obj X.V)
  actionHom_comp f g p q := hom_ext (actionHom_comp f.hom.hom g.hom.hom p.hom q.hom)
  actionAssocIso_hom_naturality f g p := hom_ext
    (actionAssocIso_hom_naturality f.hom.hom g.hom.hom p.hom)
  actionUnitIso_hom_naturality f := hom_ext (actionUnitIso_hom_naturality (C := ModuleCat k) f.hom)
  whiskerLeft_actionHomLeft V {_ _} f X := hom_ext (whiskerLeft_actionHomLeft V.V.obj f.hom.hom X.V)
  whiskerRight_actionHomLeft V f X := hom_ext (whiskerRight_actionHomLeft V.V.obj f.hom.hom X.V)
  associator_actionHom U V W X := by
    apply hom_ext
    simp only [comp_hom, tensorMap, Action.associator_hom_hom]
    exact associator_actionHom U.V.obj V.V.obj W.V.obj X.V
  leftUnitor_actionHom V X := by
    apply hom_ext
    simp only [comp_hom, tensorMap, Action.leftUnitor_hom_hom]
    exact leftUnitor_actionHom V.V.obj X.V
  rightUnitor_actionHom V X := by
    apply hom_ext
    simp only [comp_hom, tensorMap, Action.rightUnitor_hom_hom]
    exact rightUnitor_actionHom V.V.obj X.V

section Subgroup
variable {L : Subgroup G} {ψ : L → L → kˣ}

/-- EGNO 7.4.9, with the canonical inclusion of a subgroup. -/
instance subgroupAction : MonoidalLeftAction (FDRep k G) (ProjectiveRep ψ) :=
  actionOfHom L.subtype ψ

@[simp] theorem action_ρ_apply_tmul (V : FDRep k G) (X : ProjectiveRep ψ)
    (g : L) (v : V) (x : X.V) :
    (V ⊙ₗ X).ρ g (v ⊗ₜ[k] x) = V.ρ g.val v ⊗ₜ[k] X.ρ g x := rfl

@[simp] theorem actionHom_apply_tmul {V W : FDRep k G} {X Y : ProjectiveRep ψ}
    (f : V ⟶ W) (g : X ⟶ Y) (v : V) (x : X.V) :
    (f ⊙ₗₘ g).hom.hom (v ⊗ₜ[k] x) = f.hom.hom.hom v ⊗ₜ[k] g.hom.hom x := rfl

@[simp] theorem actionAssocIso_apply_tmul (V W : FDRep k G) (X : ProjectiveRep ψ)
    (v : V) (w : W) (x : X.V) :
    (αₗ V W X).hom.hom.hom ((v ⊗ₜ[k] w) ⊗ₜ[k] x) = v ⊗ₜ[k] (w ⊗ₜ[k] x) := rfl

@[simp] theorem actionUnitIso_apply_tmul (X : ProjectiveRep ψ) (r : k) (x : X.V) :
    (λₗ[FDRep k G] X).hom.hom.hom (r ⊗ₜ[k] x) = r • x := rfl

end Subgroup
end CatLib.ProjectiveRep
