/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 00:02:41 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EilenbergWatts.Equivalence

/-! # Balanced tensor products in the Eilenberg–Watts equivalence

The maps `tensorIncl M X x` exhibit the value on `X` as a tensor product
over `A`. On two bimodules `relativePair M N y` gives the pure tensors
of the transported monoidal product, with both outer actions and the
universal property for bimodule maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
open CategoryTheory Limits MonoidalCategory
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

section Balanced
variable (M : CentralBimodule k A)

/-- The universal balanced map into the value of the tensor functor. -/
def tensorPresentation : TensorPresentation (regular A) ((tensorFunctor k A).obj M).obj := by
  let G := (tensorFunctor k A).obj M
  have : G.obj.Additive := rightExactEnd_additive k A G
  have := rightExactEnd_preserves k A G
  let e := (CentralBimodule.forget k A).mapIso (coefficient M)
  let act := M.action.toRingHom.comp (regularEnd A).symm.toRingHom
  apply (presentation G.obj).changeCoefficient e act
  intro a
  obtain ⟨r, rfl⟩ := (regularEnd A).surjective a
  change (M.action ((regularEnd A).symm (regularEnd A r))).asHom ≫ (coefficient M).hom.hom =
    (coefficient M).hom.hom ≫ G.obj.map (regularEnd A r).asHom
  rw [RingEquiv.symm_apply_apply]
  exact (coefficient M).hom.comm r

/-- The map sending x to (m ↦ m ⊗ x). -/
def tensorIncl (X : ModuleCat.{u} A) :
    X →+ (M.V ⟶ ((tensorFunctor k A).obj M).obj.obj X) :=
  ((tensorPresentation M).pair X).comp (elementEquiv X).toAddMonoidHom

theorem tensorIncl_eq (X : ModuleCat.{u} A) (x : X) :
    tensorIncl M X x =
      (coefficient M).hom.hom ≫ ((tensorFunctor k A).obj M).obj.map (elementEquiv X x) := rfl

theorem tensorIncl_balance (X : ModuleCat.{u} A) (x : X) (a : A) :
    tensorIncl M X (a • x) = (M.action (.op a)).asHom ≫ tensorIncl M X x := by
  let G := (tensorFunctor k A).obj M
  rw [tensorIncl_eq, tensorIncl_eq, ← regularEnd_comp, G.obj.map_comp]
  exact ((coefficient M).hom.comm_assoc (.op a) (G.obj.map (elementEquiv X x))).symm

@[reassoc]
theorem tensorIncl_naturality {X Z : ModuleCat.{u} A} (x : X) (f : X ⟶ Z) :
    tensorIncl M X x ≫ ((tensorFunctor k A).obj M).obj.map f =
      tensorIncl M Z (f.hom x) := by
  have e : elementEquiv X x ≫ f = elementEquiv Z (f.hom x) :=
    ModuleCat.hom_ext (LinearMap.ext fun a => map_smul f.hom a x)
  rw [tensorIncl_eq, tensorIncl_eq, Category.assoc, ← Functor.map_comp, e]

/-- The inverse to evaluation is tensor product over A, including its universal property. -/
theorem tensorIncl_universal {X Y : ModuleCat.{u} A} (b : X →+ (M.V ⟶ Y))
    (hb : ∀ (a : A) (x : X), b (a • x) = (M.action (.op a)).asHom ≫ b x) :
    ∃! g : ((tensorFunctor k A).obj M).obj.obj X ⟶ Y, ∀ x, tensorIncl M X x ≫ g = b x := by
  let c := b.comp (elementEquiv X).symm.toAddMonoidHom
  have val (x : X) : c (elementEquiv X x) = b x := by simp [c]
  have h (a : regular A ⟶ regular A) (u : regular A ⟶ X) :
      c (a ≫ u) = ((tensorPresentation M).action (.of a)).asHom ≫ c u := by
    obtain ⟨r, hr⟩ := (regularEnd A).surjective (End.of a)
    obtain ⟨x, rfl⟩ := (elementEquiv X).surjective u
    have eq : a = (regularEnd A r).asHom := congrArg End.asHom hr.symm
    have comp : (regularEnd A r).asHom ≫ elementEquiv X x = elementEquiv X (r.unop • x) :=
      regularEnd_comp X x r.unop
    rw [eq, comp, val, val]
    change _ = (M.action ((regularEnd A).symm (regularEnd A r))).asHom ≫ b x
    rw [RingEquiv.symm_apply_apply]
    exact hb r.unop x
  obtain ⟨g, hg, uniq⟩ := (tensorPresentation M).universal c h
  refine ⟨g, fun x => (hg (elementEquiv X x)).trans (val x), fun f hf => uniq f ?_⟩
  intro u
  obtain ⟨x, rfl⟩ := (elementEquiv X).surjective u
  exact (hf x).trans (val x).symm

variable {M} {N : CentralBimodule k A}

@[reassoc]
theorem coefficient_naturality (p : M ⟶ N) :
    (coefficient M).hom.hom ≫ ((tensorFunctor k A).map p).hom.app (regular A) =
      p.hom ≫ (coefficient N).hom.hom :=
  congrArg CentralBimodule.Hom.hom
    ((evaluationEquivalence k A).counitIso.inv.naturality p).symm

/-- A bimodule map induces the expected map on pure tensors. -/
@[reassoc]
theorem tensorIncl_map (p : M ⟶ N) (X : ModuleCat.{u} A) (x : X) :
    tensorIncl M X x ≫ ((tensorFunctor k A).map p).hom.app X = p.hom ≫ tensorIncl N X x := by
  rw [tensorIncl_eq, tensorIncl_eq, Category.assoc, NatTrans.naturality,
    ← Category.assoc, coefficient_naturality, Category.assoc]

variable (M N : CentralBimodule k A)

/-- Evaluate the inner tensor functor at A before applying the outer one. -/
def tensorObjIso : ((tensorFunctor k A).obj M).obj.obj N.V ≅ (M ⊗ N).V :=
  ((tensorFunctor k A).obj M).obj.mapIso ((CentralBimodule.forget k A).mapIso (coefficient N))

/-- The canonical family of left-linear maps m ↦ m ⊗ n. -/
def relativePair : N.V →+ (M.V ⟶ (M ⊗ N).V) :=
  (Preadditive.rightComp M.V (tensorObjIso M N).hom).comp (tensorIncl M N.V)

theorem relativePair_eq (y : N.V) :
    relativePair M N y = tensorIncl M N.V y ≫ (tensorObjIso M N).hom := rfl

theorem relativePair_balance (y : N.V) (a : A) :
    relativePair M N (a • y) = (M.action (.op a)).asHom ≫ relativePair M N y := by
  rw [relativePair_eq, tensorIncl_balance, Category.assoc, relativePair_eq]

theorem tensorObjIso_comm (a : Aᵐᵒᵖ) :
    ((tensorFunctor k A).obj M).obj.map (N.action a).asHom ≫ (tensorObjIso M N).hom =
      (tensorObjIso M N).hom ≫ ((M ⊗ N).action a).asHom := by
  let F := ((tensorFunctor k A).obj M).obj
  change F.map _ ≫ F.map (coefficient N).hom.hom =
    F.map (coefficient N).hom.hom ≫ F.map (((evaluation k A).obj
      ((tensorFunctor k A).obj N)).action a).asHom
  rw [← F.map_comp, ← F.map_comp, (coefficient N).hom.comm]

/-- The outer right action is the given action on N. -/
@[reassoc]
theorem relativePair_action (a : Aᵐᵒᵖ) (y : N.V) :
    relativePair M N ((N.action a).asHom.hom y) =
      relativePair M N y ≫ ((M ⊗ N).action a).asHom := by
  rw [relativePair_eq, relativePair_eq, ← tensorIncl_naturality, Category.assoc,
    tensorObjIso_comm, Category.assoc]

/-- This is the usual balanced tensor product on the underlying left modules. -/
theorem relativePair_universal {Y : ModuleCat.{u} A} (b : N.V →+ (M.V ⟶ Y))
    (hb : ∀ (a : A) (y : N.V), b (a • y) = (M.action (.op a)).asHom ≫ b y) :
    ∃! g : (M ⊗ N).V ⟶ Y, ∀ y, relativePair M N y ≫ g = b y := by
  obtain ⟨g, hg, uniq⟩ := tensorIncl_universal M b hb
  refine ⟨(tensorObjIso M N).inv ≫ g, fun y => ?_, fun f hf => ?_⟩
  · rw [relativePair_eq, Category.assoc, Iso.hom_inv_id_assoc, hg]
  · apply (cancel_epi (tensorObjIso M N).hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply uniq
    intro y
    rw [← Category.assoc]
    exact hf y

/-- Two maps out of the tensor product agree if they agree on pure tensors. -/
theorem relativePair_ext {Y : ModuleCat.{u} A} {f g : (M ⊗ N).V ⟶ Y}
    (h : ∀ y, relativePair M N y ≫ f = relativePair M N y ≫ g) : f = g := by
  let b := (Preadditive.rightComp M.V g).comp (relativePair M N)
  have hb (a : A) (y : N.V) : b (a • y) = (M.action (.op a)).asHom ≫ b y := by
    change relativePair M N (a • y) ≫ g = _ ≫ relativePair M N y ≫ g
    rw [relativePair_balance, Category.assoc]
  exact (relativePair_universal M N b hb).unique h (fun _ => rfl)

/-- Right equivariance descends uniquely to a bimodule map. -/
theorem relativePair_bimodule {P : CentralBimodule k A} (b : N.V →+ (M.V ⟶ P.V))
    (hb : ∀ (a : A) (y : N.V), b (a • y) = (M.action (.op a)).asHom ≫ b y)
    (hr : ∀ (a : Aᵐᵒᵖ) (y : N.V), b ((N.action a).asHom.hom y) = b y ≫ (P.action a).asHom) :
    ∃! g : M ⊗ N ⟶ P, ∀ y, relativePair M N y ≫ g.hom = b y := by
  obtain ⟨g, hg, uniq⟩ := relativePair_universal M N b hb
  refine ⟨⟨g, fun a => relativePair_ext M N (fun y => ?_)⟩, hg,
    fun f hf => CentralBimodule.hom_ext (uniq f.hom hf)⟩
  rw [← Category.assoc, ← relativePair_action, hg, hr, ← Category.assoc, hg]

variable {M N} {M' N' : CentralBimodule k A}

theorem tensorObjIso_naturality (p : M ⟶ M') (q : N ⟶ N') :
    (tensorObjIso M N).hom ≫ (p ⊗ₘ q).hom =
      ((tensorFunctor k A).map p).hom.app N.V ≫
        ((tensorFunctor k A).obj M').obj.map q.hom ≫ (tensorObjIso M' N').hom := by
  let F := ((tensorFunctor k A).obj M).obj
  let F' := ((tensorFunctor k A).obj M').obj
  let α := ((tensorFunctor k A).map p).hom
  let β := ((tensorFunctor k A).map q).hom
  change F.map (coefficient N).hom.hom ≫ (β ◫ α).app (regular A) =
    α.app N.V ≫ F'.map q.hom ≫ F'.map (coefficient N').hom.hom
  rw [NatTrans.hcomp_app]
  refine (α.naturality_assoc (coefficient N).hom.hom (F'.map (β.app (regular A)))).trans ?_
  apply congrArg (α.app N.V ≫ ·)
  exact (F'.map_comp _ _).symm.trans
    ((congrArg F'.map (coefficient_naturality q)).trans (F'.map_comp _ _))

/-- The tensor of morphisms sends m ⊗ n to p(m) ⊗ q(n). -/
@[reassoc]
theorem relativePair_tensorHom (p : M ⟶ M') (q : N ⟶ N') (y : N.V) :
    relativePair M N y ≫ (p ⊗ₘ q).hom = p.hom ≫ relativePair M' N' (q.hom.hom y) := by
  rw [relativePair_eq, Category.assoc, tensorObjIso_naturality, tensorIncl_map_assoc,
    tensorIncl_naturality_assoc, relativePair_eq]

end Balanced

end CatLib.ModuleEilenbergWatts
