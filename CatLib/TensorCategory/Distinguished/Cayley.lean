/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:47:31 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.ModularObject
public import CatLib.TensorCategory.Center.Finite
public import CatLib.CategoryTheory.Abelian.DualYoneda
public import CatLib.CategoryTheory.Linear.FiniteCopowerFunctor

/-! # The left adjoint of right tensoring at Shimizu's functor J -/

@[expose] public section
noncomputable section
namespace CatLib.Radford.Cayley
open CategoryTheory MonoidalCategory Category Limits Opposite FiniteCopower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
attribute [local instance] Abelian.hasFiniteBiproducts
universe v
variable (k : Type v) [Field k] {C : Type*} [Category.{v} C] [FiniteMultitensorCategory k C]

def lift (X M : C) : ((Xᘁ : C) ⟶ M) ≃ₗ[k] (𝟙_ C ⟶ X ⊗ M) :=
  Linear.homCongr k (ρ_ (Xᘁ)).symm (Iso.refl _) ≪≫ₗ
    tensorLeftHomLinearEquiv k (𝟙_ C) X (Xᘁ) M

theorem lift_apply (X M : C) (f : (Xᘁ : C) ⟶ M) :
    lift k X M f = η_ X (Xᘁ) ≫ X ◁ f := by
  change (λ_ (𝟙_ C)).inv ≫ η_ X (Xᘁ) ▷ _ ≫ (α_ _ _ _).hom ≫
    X ◁ (((ρ_ (Xᘁ)).hom ≫ f) ≫ 𝟙 _) = _
  monoidal

def bend (X : C) : (X ⟶ 𝟙_ C) ≃ₗ[k] (𝟙_ C ⟶ (Xᘁ : C)) :=
  Linear.homCongr k (λ_ X).symm (Iso.refl _) ≪≫ₗ
    tensorRightHomLinearEquiv k (𝟙_ C) X (Xᘁ) (𝟙_ C) ≪≫ₗ
      Linear.homCongr k (Iso.refl _) (λ_ (Xᘁ))

theorem bend_apply (X : C) (f : X ⟶ 𝟙_ C) :
    bend k X f = η_ X (Xᘁ) ≫ f ▷ _ ≫ (λ_ _).hom := by
  change (𝟙 _ ≫ ((ρ_ _).inv ≫ _ ◁ η_ X (Xᘁ) ≫ (α_ _ _ _).inv ≫
    (((λ_ X).hom ≫ f) ≫ 𝟙 _) ▷ _)) ≫ (λ_ _).hom = _
  monoidal

variable (C) in
def U : Cᵒᵖ ⥤ ModuleCat.{v} k :=
  ((linearCoyoneda k C).obj (op (𝟙_ C))).op ⋙ FiniteVectorDual.dualize k

variable (C) in
def sourceIso : (rightDualEquivalence C).functor ⋙ U k C ≅
    FiniteVectorDual.probe k (𝟙_ C) :=
  NatIso.ofComponents (fun X => (bend k X).dualMap.toModuleIso) (by
    intro X Y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro g
    change Module.Dual k (𝟙_ C ⟶ (Xᘁ : C)) at a
    change a (bend k Y g ≫ fᘁ) = a (bend k X (f ≫ g))
    congr 1
    rw [bend_apply,bend_apply,assoc,assoc,← leftUnitor_naturality,
      ← whisker_exchange_assoc,← assoc,coevaluation_comp_rightAdjointMate,
      comp_whiskerRight,assoc,assoc])

def targetIso (M : C) : (rightDualEquivalence C).functor ⋙ (linearYoneda k C).obj M ≅
    tensorRight M ⋙ (linearCoyoneda k C).obj (op (𝟙_ C)) :=
  NatIso.ofComponents (fun X => (lift k X M).toModuleIso) (by
    intro X Y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change lift k Y M (fᘁ ≫ a) = lift k X M a ≫ f ▷ M
    rw [lift_apply,lift_apply,whiskerLeft_comp,← assoc,coevaluation_comp_rightAdjointMate,
      assoc,assoc,whisker_exchange])


variable (C) in
local instance finite (X : C) :
    Module.Finite k ((FiniteVectorDual.probe k (𝟙_ C)).obj X) :=
  inferInstanceAs (Module.Finite k (Module.Dual k (X ⟶ 𝟙_ C)))

variable (C) in
def J : C ⥤ C := ofFunctor k (FiniteVectorDual.probe k (𝟙_ C)) (𝟙_ C)

variable (C) in
theorem J_rex : rightExactLinear k C C (J k C) := by
  let h := FiniteVectorDual.probe_exact (k := k) (𝟙_ C)
  let : PreservesFiniteColimits (FiniteVectorDual.probe k (𝟙_ C)) := h.1
  let := h.2
  unfold J
  exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩

def copower (F : C ⥤ C) :
    (FiniteVectorDual.probe k (𝟙_ C) ⟶ F ⋙ (linearCoyoneda k C).obj (op (𝟙_ C))) ≃
      (J k C ⟶ F) where
  toFun t := {
    app X := desc k (t.app X).hom
    naturality := by
      intro X Y f
      apply hom_ext k
      intro a
      unfold J
      rw [ι_ofFunctor_map_assoc,ι_desc,ι_desc_assoc]
      exact congrArg (fun u => ModuleCat.Hom.hom u a) (t.naturality f) }
  invFun s := {
    app X := ModuleCat.ofHom (homEquiv k ((FiniteVectorDual.probe k (𝟙_ C)).obj X) (𝟙_ C) (F.obj X) (s.app X))
    naturality := by
      intro X Y f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact (congrArg (· ≫ s.app Y) (ι_ofFunctor_map k (FiniteVectorDual.probe k (𝟙_ C)) (𝟙_ C) f a).symm).trans
        (by rw [assoc]; exact (congrArg (_ ≫ ·) (s.naturality f)).trans (assoc _ _ _).symm) }
  left_inv t := NatTrans.ext (funext fun X => ModuleCat.hom_ext (LinearMap.ext fun a =>
    ι_desc k (t.app X).hom a))
  right_inv t := NatTrans.ext (funext fun X => (homEquiv k ((FiniteVectorDual.probe k (𝟙_ C)).obj X) (𝟙_ C) (F.obj X)).symm_apply_apply (t.app X))

def comparison (M : C) : (U k C ⟶ (linearYoneda k C).obj M) ≃ (J k C ⟶ tensorRight M) :=
  let W := (Functor.whiskeringLeft C Cᵒᵖ (ModuleCat.{v} k)).obj (rightDualEquivalence C).functor
  (Functor.FullyFaithful.ofFullyFaithful W).homEquiv.trans
    ((Iso.homCongr (sourceIso k C) (targetIso k M)).trans (copower k (tensorRight M)))

def fromModular (M : C) (f : modular k C ⟶ M) : U k C ⟶ (linearYoneda k C).obj M where
  app X := ModuleCat.ofHom ((Linear.rightComp k X.unop f).comp
    ((modularPair k C).nakayama.ι X.unop))
  naturality := by
    intro X Y g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    let d := (modularPair k C).nakayama
    change d.ι Y.unop (LinearMap.comp a (Linear.rightComp k _ g.unop)) ≫ f =
      g.unop ≫ d.ι X.unop a ≫ f
    rw [d.ι_natural,assoc]

def coendEquiv (M : C) :
    (modular k C ⟶ M) ≃ (U k C ⟶ (linearYoneda k C).obj M) :=
  Equiv.ofBijective (fromModular k M) (by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro t
    let d := (modularPair k C).nakayama
    let u : ∀ X : C, Module.Dual k (𝟙_ C ⟶ X) →ₗ[k] (X ⟶ M) := fun X => (t.app (op X)).hom
    obtain ⟨f,h,w⟩ := d.coend u (by
      intro X Y g a
      exact congrArg (fun z => ModuleCat.Hom.hom z a) (t.naturality g.op))
    exact ⟨f,NatTrans.ext (funext fun X => ModuleCat.hom_ext (LinearMap.ext (h X.unop))),
      fun s hs => w s fun X a =>
        congrArg (fun z => ModuleCat.Hom.hom z a) (NatTrans.congr_app hs (op X))⟩)

/-- The left adjoint at J, expressed by its universal property. -/
def adjunction (M : C) : (modular k C ⟶ M) ≃ (J k C ⟶ tensorRight M) :=
  (coendEquiv k M).trans (comparison k M)

theorem adjunction_app {M : C} (f : modular k C ⟶ M) (X : C)
    (a : Module.Dual k (X ⟶ 𝟙_ C)) :
    ι k ((FiniteVectorDual.probe k (𝟙_ C)).obj X) (𝟙_ C) a ≫ (adjunction k M f).app X =
    lift k X M ((modularPair k C).nakayama.ι (Xᘁ) ((bend k X).dualMap.symm a) ≫ f) := by
  let z := (Iso.homCongr (sourceIso k C) (targetIso k M))
    (Functor.whiskerLeft (rightDualEquivalence C).functor (fromModular k M f))
  exact ι_desc k (z.app X).hom a

theorem adjunction_natural {M N : C} (f : modular k C ⟶ M) (g : M ⟶ N) :
    adjunction k N (f ≫ g) = adjunction k M f ≫ (tensoringRight C).map g := by
  ext X
  apply hom_ext k
  intro a
  change _ = _ ≫ (adjunction k M f).app X ≫ X ◁ g
  rw [← assoc,adjunction_app,adjunction_app,lift_apply,lift_apply,
    whiskerLeft_comp,whiskerLeft_comp,whiskerLeft_comp,assoc,assoc]

end CatLib.Radford.Cayley
