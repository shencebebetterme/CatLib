/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:31:36 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProbeNaturality
public import CatLib.TensorCategory.Module.ActionEnd.RelativeSerre

/-! # Action ends of Yoneda probes -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v
variable {k : Type v} [Field k] {C M : Type*} [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
local notation "A" => action k C M
local notation "U" => right k C M

open ProjectiveEvaluation ModuleInternalHom
variable {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    {P Q : M} [Projective P] [Projective Q] (d : Partner k P) (e : Partner k Q)


variable (C) in
/-- The action end of Hom(P,−) ⊗ X represents the internal Hom from
the partner of P to X. -/
def probeInternal (X : M) :
    ModuleInternalHom C d.obj X ((U).obj (probe k P X)) where
  homEquiv {T} := ((adj k C M).homEquiv T _).symm.trans (d.intoProbe ((A).obj T) X)
  homEquiv_comp {T T'} f g := by
    let a := adj k C M
    let F := probe k P X
    change ((a.homEquiv T F).symm (f ≫ g)).hom.app d.obj ≫ d.projection X (𝟙 _) =
      f ⊵ₗ d.obj ≫ ((a.homEquiv T' F).symm g).hom.app d.obj ≫ d.projection X (𝟙 _)
    rw [a.homEquiv_naturality_left_symm]
    exact assoc _ _ _

def onProbe (X : M) : H d.obj X ≅ (U).obj (probe k P X) :=
  (h d.obj X).uniqueUpToIso (probeInternal C d X)

theorem onProbe_eq {X : M} {T : C} (g : T ⟶ H d.obj X) :
    (probeInternal C d X).homEquiv (g ≫ (onProbe h d X).hom) =
      (h d.obj X).homEquiv g := by
  rw [Functor.RepresentableBy.homEquiv_comp]
  let b := probeInternal C d X
  change g ⊵ₗ d.obj ≫ b.homEquiv (b.homEquiv.symm ((h d.obj X).homEquiv (𝟙 _))) = _
  rw [Equiv.apply_symm_apply]
  exact ((h d.obj X).homEquiv_eq g).symm

theorem onProbe_natural {X Y : M} (f : P ⟶ Q) (g : X ⟶ Y) :
    (onProbe h e X).hom ≫ (U).map (changeProbe f g) =
      precompose (h d.obj X) (h e.obj X) (d.move e f) ≫
        (functor (h d.obj)).map g ≫ (onProbe h d Y).hom := by
  apply (probeInternal C d Y).homEquiv.injective
  rw [← assoc _ _ (onProbe h d Y).hom,onProbe_eq]
  let a := adj k C M
  let T := H e.obj X
  let w := (a.homEquiv T (probe k Q X)).symm (onProbe h e X).hom
  have t : w.hom.app e.obj ≫ e.projection X (𝟙 _) = (h e.obj X).eval :=
    Equiv.apply_symm_apply (probeInternal C e X).homEquiv _
  let r := d.move e f
  have s : w.hom.app d.obj ≫ e.projection X r = T ⊴ₗ r ≫ (h e.obj X).eval := by
    rw [← t,← assoc]
    change _ = ((((A).obj T).obj.map r ≫ w.hom.app e.obj)) ≫ _
    rw [w.hom.naturality,assoc,e.projection_natural,comp_id]
  change ((a.homEquiv T _).symm (_ ≫ (U).map (changeProbe f g))).hom.app d.obj ≫
    d.projection Y (𝟙 _) = actingHomEquiv (h d.obj Y) T _
  rw [a.homEquiv_naturality_right_symm,homEquiv_postcompose]
  change (w.hom.app d.obj ≫ (changeProbe f g).hom.app d.obj) ≫ _ =
    actingHomEquiv (h d.obj X) _ (precompose _ _ r) ≫ g
  rw [assoc,d.change_projection e,id_comp,← assoc,s,precompose,Equiv.apply_symm_apply]

end CatLib.ActionEnd
