/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The functor from local modules to retracts of free modules is monoidal.
-/
public import CatLib.TensorCategory.LocalBridge.Functor
public import CatLib.TensorCategory.LocalBridge.Pull

@[expose] public section
/-!
# The functor from local modules to retracts of free modules is monoidal

Let `A` be a separable commutative algebra of a braided monoidal category `C` with
coequalizers preserved by the tensor product.  The functor `CatLib.LocalModules.toProjMod hA`
sends a local module `M` to the free module on `M` with the idempotent `M ⟶ M ⊗ A`, the
section of the action.  This file shows that it is monoidal, for the tensor product `⊗_A` of
local modules and the tensor product of retracts of free modules
(`CatLib.LocalModules.toProjMod_monoidal`).

A morphism `φ` from a retract of a free module to the image of `M` is determined by the
morphism `CatLib.LocalModules.ev hA φ` of `C`, and all structure morphisms are described that
way:

* the tensorator `CatLib.LocalModules.toProjModTensorIso hA M N` corresponds to the projection
  `M ⊗ N ⟶ M ⊗_A N` (`CatLib.LocalModules.ev_μ`); its inverse is induced by the tensor product
  of the idempotents of `M` and `N`, which factors through the projection
  (`CatLib.LocalModules.tensorSec`);
* the unit isomorphism `CatLib.LocalModules.toProjModUnitIso hA` corresponds to the unit
  `𝟙 ⟶ A` of the algebra (`CatLib.LocalModules.ev_ε`).
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj Limits

namespace CatLib.LocalModules
open CatLib.TensorCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

/-! ### Morphisms to the image of a module -/

/-- The action of `A` on a module `M`, as a morphism of free modules, followed by the
idempotent of `M`, is the action of `A` on the free module on `M` followed by the
idempotent: the section of the action is a morphism of modules. -/
theorem inc_act_comp_idem (hA : IsSeparableAlgebraObject A) (M : LocalModules A) :
    (FreeMod.inc M.obj.a : (FreeMod.of (M.obj.A ⊗ A) : FreeMod A) ⟶ FreeMod.of M.obj.A) ≫ idem hA M =
      FreeMod.counit A M.obj.A ≫ idem hA M := by
  ext
  rw [FreeMod.of_inc_comp_hom, FreeMod.counit_comp_hom]
  exact act_sec hA M

/-- The idempotent of a module `M` acts trivially on the morphisms of modules out of `M`. -/
theorem pull_idem (hA : IsSeparableAlgebraObject A) {M K : LocalModules A} (f : M ⟶ K) :
    pull K (idem hA M) f.hom.f = f.hom.f := by
  rw [pull_def, idem_hom, ← (hom_comm f), sec_act_assoc]

/-- The idempotent of a module `M` acts trivially on the identity of `M`. -/
theorem pull_idem_id (hA : IsSeparableAlgebraObject A) (M : LocalModules A) :
    pull M (idem hA M) (𝟙 M.obj.A) = 𝟙 M.obj.A :=
  pull_idem hA (𝟙 M)

/-- The morphism to a module `M` that corresponds to a morphism `φ` to the image of `M` is
the action of the underlying morphism of free modules on the identity of `M`. -/
theorem pull_id_eq_ev (hA : IsSeparableAlgebraObject A) {U : ProjMod A} {M : LocalModules A}
    (φ : U ⟶ (toProjMod hA).obj M) : pull M φ.f (𝟙 M.obj.A) = ev hA φ :=
  congrArg (φ.f.hom ≫ ·)
    ((congrArg (· ≫ M.obj.a) (id_whiskerRight M.obj.A A)).trans (Category.id_comp _))

/-- The identity of the image of a module `M` corresponds to the identity of `M`. -/
theorem ev_id (hA : IsSeparableAlgebraObject A) (M : LocalModules A) :
    ev hA (𝟙 ((toProjMod hA).obj M)) = 𝟙 M.obj.A :=
  sec_act hA M

/-- A morphism of modules `s` from a module `K` to the free module on `W`, as a morphism of
free modules from the free module on `K`, is fixed by the idempotent of `K`. -/
theorem idem_comp_kl (hA : IsSeparableAlgebraObject A) (K : LocalModules A) {W : C} (s : K.obj.A ⟶ W ⊗ A)
    (hs : K.obj.a ≫ s = s ▷ A ≫ FreeMod.act A W) :
    idem hA K ≫ FreeMod.kl s = FreeMod.kl s := by
  ext
  rw [FreeMod.comp_hom, idem_hom, FreeMod.kl_hom, ← hs, sec_act_assoc]

/-- The morphism to the image of a module `K` given by a morphism `g` of `C`, followed by a
morphism of modules `s` from `K` to the free module on `W`, is the composite `g ≫ s`. -/
theorem lift_f_comp_kl (hA : IsSeparableAlgebraObject A) {U : ProjMod A} {K : LocalModules A}
    (g : U.X.obj ⟶ K.obj.A) (hg : U.p.hom ≫ g ▷ A ≫ K.obj.a = g) {W : C} (s : K.obj.A ⟶ W ⊗ A)
    (hs : K.obj.a ≫ s = s ▷ A ≫ FreeMod.act A W) :
    (lift hA g hg).f ≫ FreeMod.kl s = (⟨g ≫ s⟩ : U.X ⟶ FreeMod.of W) := by
  ext
  change (g ≫ sec hA K) ≫ s ▷ A ≫ FreeMod.act A W = g ≫ s
  rw [Category.assoc, ← hs, sec_act_assoc]

section Unitor

variable [IsCommMonObj A]

/-- The left unitor of the image of a module `M` corresponds to the left unitor of `M`. -/
theorem ev_leftUnitor_hom (hA : IsSeparableAlgebraObject A) (M : LocalModules A) :
    ev hA (λ_ ((toProjMod hA).obj M)).hom = (λ_ M.obj.A).hom := by
  have h : pull M ((𝟙_ (FreeMod A) ◁ idem hA M) ≫
      (FreeMod.inc (λ_ M.obj.A).hom : (FreeMod.of (𝟙_ C ⊗ M.obj.A) : FreeMod A) ⟶ FreeMod.of M.obj.A))
      (𝟙 M.obj.A) = (λ_ M.obj.A).hom := by
    rw [pull_comp, pull_inc, pull_unit_whiskerLeft, pull_idem_id, Category.comp_id]
  exact (pull_id_eq_ev hA (λ_ ((toProjMod hA).obj M)).hom).symm.trans h

/-- The right unitor of the image of a module `M` corresponds to the right unitor of `M`. -/
theorem ev_rightUnitor_hom (hA : IsSeparableAlgebraObject A) (M : LocalModules A) :
    ev hA (ρ_ ((toProjMod hA).obj M)).hom = (ρ_ M.obj.A).hom := by
  have h : pull M ((idem hA M ▷ 𝟙_ (FreeMod A)) ≫
      (FreeMod.inc (ρ_ M.obj.A).hom : (FreeMod.of (M.obj.A ⊗ 𝟙_ C) : FreeMod A) ⟶ FreeMod.of M.obj.A))
      (𝟙 M.obj.A) = (ρ_ M.obj.A).hom := by
    rw [pull_comp, pull_inc, pull_whiskerRight_unit, pull_idem_id, Category.comp_id]
  exact (pull_id_eq_ev hA (ρ_ ((toProjMod hA).obj M)).hom).symm.trans h

end Unitor

section Tensor

/-! ### The tensor product of two idempotents -/

/-- The tensor product of the idempotents of two modules, an endomorphism of the free module
on the tensor product of their underlying objects. -/
noncomputable def tensorIdem (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    (FreeMod.of (M.obj.A ⊗ N.obj.A) : FreeMod A) ⟶ FreeMod.of (M.obj.A ⊗ N.obj.A) :=
  idem hA M ⊗ₘ idem hA N

/-- The tensor product of the idempotents of two modules, as a composite of whiskered
idempotents. -/
theorem tensorIdem_eq (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    tensorIdem hA M N = idem hA M ▷ FreeMod.of N.obj.A ≫ FreeMod.of M.obj.A ◁ idem hA N :=
  rfl

variable [IsCommMonObj A]

/-- The tensor product of the idempotents of two modules is idempotent. -/
theorem tensorIdem_comp_tensorIdem (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    tensorIdem hA M N ≫ tensorIdem hA M N = tensorIdem hA M N := by
  rw [tensorIdem, tensorHom_comp_tensorHom, idem_comp_idem, idem_comp_idem]

/-- The tensor product of the idempotents of two modules is linear for the action of `A` on
the second factor. -/
theorem inc_act_comp_tensorIdem (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    (FreeMod.inc ((α_ M.obj.A N.obj.A A).hom ≫ M.obj.A ◁ N.obj.a) :
        (FreeMod.of ((M.obj.A ⊗ N.obj.A) ⊗ A) : FreeMod A) ⟶ FreeMod.of (M.obj.A ⊗ N.obj.A)) ≫
      tensorIdem hA M N = FreeMod.counit A (M.obj.A ⊗ N.obj.A) ≫ tensorIdem hA M N := by
  rw [← FreeMod.inc_associator_comp_whiskerLeft_counit, tensorIdem_eq, FreeMod.inc_comp,
    ← FreeMod.of_whiskerLeft_inc]
  simp only [Category.assoc]
  congr 1
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, inc_act_comp_idem,
    MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]

/-- The action of `A` on the first factor, followed by the tensor product of the idempotents
of two modules, moves the factor `A` past the second factor. -/
theorem inc_act_whiskerRight_comp_tensorIdem (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    (FreeMod.inc (M.obj.a ▷ N.obj.A) :
        (FreeMod.of ((M.obj.A ⊗ A) ⊗ N.obj.A) : FreeMod A) ⟶ FreeMod.of (M.obj.A ⊗ N.obj.A)) ≫
      tensorIdem hA M N = FreeMod.kl (FreeMod.slide A M.obj.A N.obj.A) ≫ tensorIdem hA M N := by
  rw [← FreeMod.counit_whiskerRight, tensorIdem_eq, ← FreeMod.inc_whiskerRight_of,
    ← MonoidalCategory.comp_whiskerRight_assoc, inc_act_comp_idem,
    MonoidalCategory.comp_whiskerRight_assoc]

/-- The left action of `A` on the second factor, followed by the tensor product of the
idempotents of two modules, moves the factor `A` past the second factor. -/
theorem inc_lact_comp_tensorIdem (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    (FreeMod.inc ((α_ M.obj.A A N.obj.A).hom ≫ M.obj.A ◁ ((β_ A N.obj.A).hom ≫ N.obj.a)) :
        (FreeMod.of ((M.obj.A ⊗ A) ⊗ N.obj.A) : FreeMod A) ⟶ FreeMod.of (M.obj.A ⊗ N.obj.A)) ≫
      tensorIdem hA M N = FreeMod.kl (FreeMod.slide A M.obj.A N.obj.A) ≫ tensorIdem hA M N := by
  rw [lact_eq_inv N, ← FreeMod.inc_associator_comp_whiskerLeft_braiding_counit, tensorIdem_eq,
    FreeMod.inc_comp, ← FreeMod.of_whiskerLeft_inc, FreeMod.inc_comp]
  simp only [Category.assoc]
  congr 1
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
    inc_act_comp_idem, ← Category.assoc, MonoidalCategory.whiskerLeft_comp,
    ← whisker_exchange_assoc]

/-- The tensor product of the idempotents of two modules does not see on which factor the
algebra acts. -/
theorem act_whiskerRight_comp_tensorIdem_hom (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    M.obj.a ▷ N.obj.A ≫ (tensorIdem hA M N).hom =
      (α_ M.obj.A A N.obj.A).hom ≫ M.obj.A ◁ ((β_ A N.obj.A).hom ≫ N.obj.a) ≫ (tensorIdem hA M N).hom := by
  have h := congrArg FreeMod.Hom.hom
    ((inc_act_whiskerRight_comp_tensorIdem hA M N).trans (inc_lact_comp_tensorIdem hA M N).symm)
  rw [FreeMod.of_inc_comp_hom, FreeMod.of_inc_comp_hom] at h
  simpa only [Category.assoc] using h

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection `M ⊗ N ⟶ M ⊗_A N` is fixed by the tensor product of the idempotents of the
two modules. -/
theorem pull_tensorIdem (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    pull (M ⊗ N) (tensorIdem hA M N) (tensorπ M N) = tensorπ M N := by
  rw [tensorIdem, pull_tensorHom_tensorπ, pull_idem_id, pull_idem_id, id_tensorHom_id,
    Category.id_comp]

/-! ### The tensorator -/

/-- The morphism of modules from `M ⊗_A N` to the free module on `M ⊗ N` induced by the
tensor product of the idempotents of the two modules. -/
noncomputable def tensorSec (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    (M ⊗ N).obj.A ⟶ (M.obj.A ⊗ N.obj.A) ⊗ A :=
  tensorDesc (tensorIdem hA M N).hom (act_whiskerRight_comp_tensorIdem_hom hA M N)

/-- The tensor product of the idempotents of two modules factors through the projection
`M ⊗ N ⟶ M ⊗_A N`. -/
@[reassoc]
theorem tensorπ_tensorSec (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    tensorπ M N ≫ tensorSec hA M N = (tensorIdem hA M N).hom :=
  tensorπ_desc _ (act_whiskerRight_comp_tensorIdem_hom hA M N)

/-- The morphism from `M ⊗_A N` to the free module on `M ⊗ N` commutes with the actions. -/
theorem act_comp_tensorSec (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    (M ⊗ N).obj.a ≫ tensorSec hA M N =
      tensorSec hA M N ▷ A ≫ FreeMod.act A (M.obj.A ⊗ N.obj.A) := by
  have h := congrArg FreeMod.Hom.hom (inc_act_comp_tensorIdem hA M N)
  rw [FreeMod.of_inc_comp_hom, FreeMod.counit_comp_hom] at h
  rw [← cancel_epi (tensorπ M N ▷ A), tensorπ_act_assoc, tensorπ_tensorSec,
    ← comp_whiskerRight_assoc, tensorπ_tensorSec]
  simpa only [Category.assoc] using h

/-- The morphism from `M ⊗_A N` to the free module on `M ⊗ N`, followed by the projection, is
the identity. -/
theorem pull_kl_tensorSec (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    pull (M ⊗ N) (FreeMod.kl (tensorSec hA M N)) (tensorπ M N) = 𝟙 (M ⊗ N).obj.A := by
  rw [← cancel_epi (tensorπ M N), pull_def, FreeMod.kl_hom, tensorπ_tensorSec_assoc,
    Category.comp_id]
  exact pull_tensorIdem hA M N

/-- The morphism from `M ⊗_A N` to the free module on `M ⊗ N` is fixed by the tensor product
of the idempotents of the two modules. -/
theorem kl_tensorSec_comp_tensorIdem (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    FreeMod.kl (tensorSec hA M N) ≫ tensorIdem hA M N = FreeMod.kl (tensorSec hA M N) := by
  ext
  rw [FreeMod.comp_hom, FreeMod.kl_hom, ← cancel_epi (tensorπ M N), tensorπ_tensorSec_assoc,
    tensorπ_tensorSec, ← FreeMod.comp_hom, tensorIdem_comp_tensorIdem]

/-- **The tensor product of the images of two local modules is the image of their tensor
product over `A`.**  For local modules `M` and `N` over a separable commutative algebra `A`,
the isomorphism, among the retracts of free `A`-modules, from the tensor product of the images
of `M` and `N` to the image of `M ⊗_A N`: it corresponds to the projection
`M ⊗ N ⟶ M ⊗_A N`. -/
noncomputable def toProjModTensorIso (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    (toProjMod hA).obj M ⊗ (toProjMod hA).obj N ≅ (toProjMod hA).obj (M ⊗ N) where
  hom := lift hA (U := (toProjMod hA).obj M ⊗ (toProjMod hA).obj N) (tensorπ M N)
    (pull_tensorIdem hA M N)
  inv := ⟨FreeMod.kl (tensorSec hA M N), by
    change idem hA (M ⊗ N) ≫ FreeMod.kl (tensorSec hA M N) ≫ tensorIdem hA M N =
      FreeMod.kl (tensorSec hA M N)
    rw [kl_tensorSec_comp_tensorIdem, idem_comp_kl hA (M ⊗ N) _ (act_comp_tensorSec hA M N)]⟩
  hom_inv_id := by
    apply Karoubi.Hom.ext
    refine (lift_f_comp_kl hA (U := (toProjMod hA).obj M ⊗ (toProjMod hA).obj N) (tensorπ M N)
      (pull_tensorIdem hA M N) (tensorSec hA M N) (act_comp_tensorSec hA M N)).trans ?_
    exact FreeMod.hom_ext (tensorπ_tensorSec hA M N)
  inv_hom_id := by
    apply toProjMod_hom_ext hA
    refine (ev_comp hA _ _).trans ?_
    refine (congrArg (pull (M ⊗ N) (FreeMod.kl (tensorSec hA M N)))
      (ev_lift hA (U := (toProjMod hA).obj M ⊗ (toProjMod hA).obj N) (tensorπ M N)
        (pull_tensorIdem hA M N))).trans ?_
    exact (pull_kl_tensorSec hA M N).trans (sec_act hA (M ⊗ N)).symm

/-- The tensorator of the images of two local modules corresponds to the projection
`M ⊗ N ⟶ M ⊗_A N`. -/
@[simp]
theorem ev_toProjModTensorIso_hom (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    ev hA (toProjModTensorIso hA M N).hom = tensorπ M N :=
  ev_lift hA (U := (toProjMod hA).obj M ⊗ (toProjMod hA).obj N) (tensorπ M N)
    (pull_tensorIdem hA M N)

/-- The tensor product of two morphisms to the images of local modules `M` and `N`, followed
by the tensorator, corresponds to the tensor product of the corresponding morphisms of `C`
followed by the projection `M ⊗ N ⟶ M ⊗_A N`. -/
theorem ev_tensorHom_comp_toProjModTensorIso_hom (hA : IsSeparableAlgebraObject A) {U U' : ProjMod A}
    {M N : LocalModules A} (φ : U ⟶ (toProjMod hA).obj M) (φ' : U' ⟶ (toProjMod hA).obj N) :
    ev hA ((φ ⊗ₘ φ') ≫ (toProjModTensorIso hA M N).hom) = (ev hA φ ⊗ₘ ev hA φ') ≫ tensorπ M N :=
  (ev_comp hA _ _).trans
    ((congrArg (pull (M ⊗ N) (φ.f ⊗ₘ φ'.f)) (ev_toProjModTensorIso_hom hA M N)).trans
      ((pull_tensorHom_tensorπ M N φ.f φ'.f).trans
        (congrArg₂ (fun a b => (a ⊗ₘ b) ≫ tensorπ M N) (pull_id_eq_ev hA φ)
          (pull_id_eq_ev hA φ'))))

/-- A morphism to the image of a local module `M`, whiskered on the right by the image of a
local module `N` and followed by the tensorator. -/
theorem ev_whiskerRight_comp_toProjModTensorIso_hom (hA : IsSeparableAlgebraObject A) {U : ProjMod A}
    {M : LocalModules A} (φ : U ⟶ (toProjMod hA).obj M) (N : LocalModules A) :
    ev hA (φ ▷ (toProjMod hA).obj N ≫ (toProjModTensorIso hA M N).hom) =
      ev hA φ ▷ N.obj.A ≫ tensorπ M N :=
  (congrArg (fun t => ev hA (t ≫ (toProjModTensorIso hA M N).hom))
    (tensorHom_id φ ((toProjMod hA).obj N)).symm).trans
    ((ev_tensorHom_comp_toProjModTensorIso_hom hA φ (𝟙 ((toProjMod hA).obj N))).trans
      ((congrArg (fun t : ((toProjMod hA).obj N).X.obj ⟶ N.obj.A => (ev hA φ ⊗ₘ t) ≫ tensorπ M N)
        (ev_id hA N)).trans (congrArg (· ≫ tensorπ M N) (tensorHom_id (ev hA φ) N.obj.A))))

/-- A morphism to the image of a local module `N`, whiskered on the left by the image of a
local module `M` and followed by the tensorator. -/
theorem ev_whiskerLeft_comp_toProjModTensorIso_hom (hA : IsSeparableAlgebraObject A) {U : ProjMod A}
    (M : LocalModules A) {N : LocalModules A} (φ : U ⟶ (toProjMod hA).obj N) :
    ev hA ((toProjMod hA).obj M ◁ φ ≫ (toProjModTensorIso hA M N).hom) =
      M.obj.A ◁ ev hA φ ≫ tensorπ M N :=
  (congrArg (fun t => ev hA (t ≫ (toProjModTensorIso hA M N).hom))
    (id_tensorHom ((toProjMod hA).obj M) φ).symm).trans
    ((ev_tensorHom_comp_toProjModTensorIso_hom hA (𝟙 ((toProjMod hA).obj M)) φ).trans
      ((congrArg (fun t : ((toProjMod hA).obj M).X.obj ⟶ M.obj.A => (t ⊗ₘ ev hA φ) ≫ tensorπ M N)
        (ev_id hA M)).trans (congrArg (· ≫ tensorπ M N) (id_tensorHom M.obj.A (ev hA φ)))))

/-! ### The unit -/

omit [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The inverse of the left unitor of `A` is a morphism of modules from `A` to the free module
on the unit object. -/
theorem mul_comp_leftUnitor_inv :
    μ[A] ≫ (λ_ A).inv = (λ_ A).inv ▷ A ≫ FreeMod.act A (𝟙_ C) := by
  simp [FreeMod.act]

omit [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The unit of `A` followed by the inverse of the left unitor of `A` is the unit of the free
module on the unit object. -/
theorem one_comp_leftUnitor_inv : η[A] ≫ (λ_ A).inv = FreeMod.unit A (𝟙_ C) := by
  simp [FreeMod.unit, unitors_equal]

/-- The unit of `A` is fixed by the idempotent of the unit object of the retracts of free
modules, the identity. -/
theorem pull_one :
    pull (𝟙_ (LocalModules A)) (𝟙_ (ProjMod A)).p (η[A] : 𝟙_ C ⟶ A) = η[A] :=
  pull_id (𝟙_ (LocalModules A)) (𝟙_ (FreeMod A)) η[A]

/-- **The unit object of the retracts of free modules is the image of the algebra.**  For a
separable commutative algebra `A`, the isomorphism from the unit object of the retracts of
free `A`-modules, the free module on the unit object of `C`, to the image of the local module
`A`: it corresponds to the unit `𝟙 ⟶ A` of the algebra. -/
noncomputable def toProjModUnitIso (hA : IsSeparableAlgebraObject A) :
    𝟙_ (ProjMod A) ≅ (toProjMod hA).obj (𝟙_ (LocalModules A)) where
  hom := lift hA (U := 𝟙_ (ProjMod A)) (N := 𝟙_ (LocalModules A)) η[A] pull_one
  inv := ⟨FreeMod.kl (V := (𝟙_ (LocalModules A)).obj.A) (W := 𝟙_ C) (λ_ A).inv,
    (congrArg (idem hA (𝟙_ (LocalModules A)) ≫ ·) (Category.comp_id _)).trans
      (idem_comp_kl hA (𝟙_ (LocalModules A)) (W := 𝟙_ C) (λ_ A).inv (mul_comp_leftUnitor_inv (A := A)))⟩
  hom_inv_id := by
    apply Karoubi.Hom.ext
    refine (lift_f_comp_kl hA (U := 𝟙_ (ProjMod A)) (K := 𝟙_ (LocalModules A)) η[A] pull_one
      (W := 𝟙_ C) (λ_ A).inv (mul_comp_leftUnitor_inv (A := A))).trans ?_
    exact FreeMod.hom_ext (one_comp_leftUnitor_inv (A := A))
  inv_hom_id := by
    apply toProjMod_hom_ext hA
    refine (ev_comp hA _ _).trans ?_
    have h : (λ_ A).inv ≫ η[A] ▷ A ≫ μ[A] = 𝟙 A := by rw [MonObj.one_mul, Iso.inv_hom_id]
    exact (congrArg (fun t : 𝟙_ C ⟶ A => (λ_ A).inv ≫ t ▷ A ≫ μ[A])
      (ev_lift hA (U := 𝟙_ (ProjMod A)) (N := 𝟙_ (LocalModules A)) η[A] pull_one)).trans
        (h.trans (ev_id hA (𝟙_ (LocalModules A))).symm)

/-- The unit isomorphism corresponds to the unit `𝟙 ⟶ A` of the algebra. -/
@[simp]
theorem ev_toProjModUnitIso_hom (hA : IsSeparableAlgebraObject A) :
    ev hA (toProjModUnitIso hA).hom = η[A] :=
  ev_lift hA (U := 𝟙_ (ProjMod A)) (N := 𝟙_ (LocalModules A)) η[A] pull_one

/-! ### The monoidal structure -/

/-- The tensorator is natural in the first module. -/
theorem map_whiskerRight_comp_toProjModTensorIso_hom (hA : IsSeparableAlgebraObject A)
    {M₁ M₂ : LocalModules A} (f : M₁ ⟶ M₂) (N : LocalModules A) :
    (toProjMod hA).map f ▷ (toProjMod hA).obj N ≫ (toProjModTensorIso hA M₂ N).hom =
      (toProjModTensorIso hA M₁ N).hom ≫ (toProjMod hA).map (f ▷ N) := by
  apply toProjMod_hom_ext hA
  rw [ev_whiskerRight_comp_toProjModTensorIso_hom, ev_map, ev_comp_map,
    ev_toProjModTensorIso_hom]
  exact (tensorπ_whiskerRight f N).symm

/-- The tensorator is natural in the second module. -/
theorem whiskerLeft_map_comp_toProjModTensorIso_hom (hA : IsSeparableAlgebraObject A) (M : LocalModules A)
    {N₁ N₂ : LocalModules A} (f : N₁ ⟶ N₂) :
    (toProjMod hA).obj M ◁ (toProjMod hA).map f ≫ (toProjModTensorIso hA M N₂).hom =
      (toProjModTensorIso hA M N₁).hom ≫ (toProjMod hA).map (M ◁ f) := by
  apply toProjMod_hom_ext hA
  rw [ev_whiskerLeft_comp_toProjModTensorIso_hom, ev_map, ev_comp_map,
    ev_toProjModTensorIso_hom]
  exact (tensorπ_whiskerLeft M f).symm

/-- The iterated projection `(M ⊗ N) ⊗ K ⟶ (M ⊗_A N) ⊗_A K` is fixed by the tensor product of
the idempotents of the three modules. -/
theorem pull_tensorIdem_whiskerRight (hA : IsSeparableAlgebraObject A) (M N K : LocalModules A) :
    pull ((M ⊗ N) ⊗ K) (tensorIdem hA M N ⊗ₘ idem hA K)
      (tensorπ M N ▷ K.obj.A ≫ tensorπ (M ⊗ N) K) = tensorπ M N ▷ K.obj.A ≫ tensorπ (M ⊗ N) K := by
  rw [← tensorHom_id, pull_tensorHom, pull_tensorIdem, pull_idem_id]

/-- The tensorator is compatible with the associators. -/
theorem toProjModTensorIso_associativity (hA : IsSeparableAlgebraObject A) (M N K : LocalModules A) :
    (toProjModTensorIso hA M N).hom ▷ (toProjMod hA).obj K ≫
        (toProjModTensorIso hA (M ⊗ N) K).hom ≫ (toProjMod hA).map (α_ M N K).hom =
      (α_ ((toProjMod hA).obj M) ((toProjMod hA).obj N) ((toProjMod hA).obj K)).hom ≫
        (toProjMod hA).obj M ◁ (toProjModTensorIso hA N K).hom ≫
          (toProjModTensorIso hA M (N ⊗ K)).hom := by
  apply toProjMod_hom_ext hA
  rw [← Category.assoc, ev_comp_map, ev_whiskerRight_comp_toProjModTensorIso_hom,
    ev_toProjModTensorIso_hom, ev_comp, ev_whiskerLeft_comp_toProjModTensorIso_hom,
    ev_toProjModTensorIso_hom]
  have h1 : (α_ ((toProjMod hA).obj M) ((toProjMod hA).obj N) ((toProjMod hA).obj K)).hom.f =
      (tensorIdem hA M N ⊗ₘ idem hA K) ≫
        (FreeMod.inc (α_ M.obj.A N.obj.A K.obj.A).hom :
          (FreeMod.of ((M.obj.A ⊗ N.obj.A) ⊗ K.obj.A) : FreeMod A) ⟶ FreeMod.of (M.obj.A ⊗ (N.obj.A ⊗ K.obj.A))) := rfl
  refine Eq.trans ?_ (congrArg (fun ψ : (FreeMod.of ((M.obj.A ⊗ N.obj.A) ⊗ K.obj.A) : FreeMod A) ⟶
      FreeMod.of (M.obj.A ⊗ (N.obj.A ⊗ K.obj.A)) =>
    pull (M ⊗ N ⊗ K) ψ (M.obj.A ◁ tensorπ N K ≫ tensorπ M (N ⊗ K))) h1.symm)
  rw [pull_comp, pull_inc, ← tensorπ_associator, ← Category.assoc, pull_comp_val,
    pull_tensorIdem_whiskerRight]

/-- The unit isomorphism and the tensorator are compatible with the left unitors. -/
theorem toProjModTensorIso_left_unitality (hA : IsSeparableAlgebraObject A) (M : LocalModules A) :
    (λ_ ((toProjMod hA).obj M)).hom =
      (toProjModUnitIso hA).hom ▷ (toProjMod hA).obj M ≫
        (toProjModTensorIso hA (𝟙_ (LocalModules A)) M).hom ≫ (toProjMod hA).map (λ_ M).hom := by
  apply toProjMod_hom_ext hA
  rw [← Category.assoc, ev_comp_map, ev_whiskerRight_comp_toProjModTensorIso_hom,
    ev_toProjModUnitIso_hom, ev_leftUnitor_hom]
  exact ((Category.assoc _ _ _).trans
    ((congrArg (η[A] ▷ M.obj.A ≫ ·) (tensorπ_leftUnitor M)).trans (lact_one M))).symm

/-- The unit isomorphism and the tensorator are compatible with the right unitors. -/
theorem toProjModTensorIso_right_unitality (hA : IsSeparableAlgebraObject A) (M : LocalModules A) :
    (ρ_ ((toProjMod hA).obj M)).hom =
      (toProjMod hA).obj M ◁ (toProjModUnitIso hA).hom ≫
        (toProjModTensorIso hA M (𝟙_ (LocalModules A))).hom ≫ (toProjMod hA).map (ρ_ M).hom := by
  apply toProjMod_hom_ext hA
  rw [← Category.assoc, ev_comp_map, ev_whiskerLeft_comp_toProjModTensorIso_hom,
    ev_toProjModUnitIso_hom, ev_rightUnitor_hom]
  exact ((Category.assoc _ _ _).trans
    ((congrArg (M.obj.A ◁ η[A] ≫ ·) (tensorπ_rightUnitor M)).trans M.act_one)).symm

/-- **The functor from local modules to retracts of free modules is monoidal.**  For a
separable commutative algebra `A`, the functor from the local `A`-modules, with the tensor
product over `A`, to the retracts of free `A`-modules is monoidal: the tensorator corresponds
to the projection `M ⊗ N ⟶ M ⊗_A N` and the unit isomorphism to the unit `𝟙 ⟶ A` of the
algebra. -/
noncomputable instance toProjMod_monoidal (hA : IsSeparableAlgebraObject A) :
    (toProjMod hA).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := toProjModUnitIso hA
      μIso := toProjModTensorIso hA
      μIso_hom_natural_left := fun f N => map_whiskerRight_comp_toProjModTensorIso_hom hA f N
      μIso_hom_natural_right := fun M f => whiskerLeft_map_comp_toProjModTensorIso_hom hA M f
      associativity := toProjModTensorIso_associativity hA
      left_unitality := toProjModTensorIso_left_unitality hA
      right_unitality := toProjModTensorIso_right_unitality hA }

/-- The tensor comparison of the functor to the retracts of free modules corresponds to the
projection `M ⊗ N ⟶ M ⊗_A N`. -/
@[simp]
theorem ev_μ (hA : IsSeparableAlgebraObject A) (M N : LocalModules A) :
    ev hA (Functor.LaxMonoidal.μ (toProjMod hA) M N) = tensorπ M N :=
  ev_toProjModTensorIso_hom hA M N

/-- The unit comparison of the functor to the retracts of free modules corresponds to the
unit `𝟙 ⟶ A` of the algebra. -/
@[simp]
theorem ev_ε (hA : IsSeparableAlgebraObject A) :
    ev hA (Functor.LaxMonoidal.ε (toProjMod hA)) = η[A] :=
  ev_toProjModUnitIso_hom hA

end Tensor

end CatLib.LocalModules
