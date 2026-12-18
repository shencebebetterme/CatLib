/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:27:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Order
public import CatLib.TensorCategory.Module.ActionEnd.End

/-! # The reflector end is the end over the full subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]

variable (P : ObjectProperty M) [P.ContainsZero] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] [P.IsClosedUnderFiniteProducts]

local notation "q" => quotient k P
local notation "T" => tau k P

def reflected (X : M) : P.FullSubcategory := ⟨(T).obj.obj X,tau_mem k P X⟩

local instance fixed_iso (Y : P.FullSubcategory) : IsIso ((q).hom.app Y.obj) :=
  quotient_iso k P Y.property

/-- Move the reflector from the output of a transformation to a restriction
of its source and target. -/
def restrictEquiv (F : M ⥤ M) : (F ⟶ (T).obj) ≃ (P.ι ⋙ F ⟶ P.ι) where
  toFun d := {
    app Y := d.app Y.obj ≫ inv ((q).hom.app Y.obj)
    naturality X Y f := by
      change F.map f.hom ≫ _ = _ ≫ f.hom
      apply (cancel_mono ((q).hom.app Y.obj)).mp
      erw [assoc, assoc, IsIso.inv_hom_id, comp_id, assoc, (q).hom.naturality f.hom,
        assoc, IsIso.inv_hom_id_assoc, d.naturality] }
  invFun d := {
    app X := F.map ((q).hom.app X) ≫ d.app (reflected k P X)
    naturality X Y f := by
      have h := d.naturality (P.homMk ((T).obj.map f) :
        reflected k P X ⟶ reflected k P Y)
      erw [← assoc, ← F.map_comp, (q).hom.naturality, F.map_comp, assoc, assoc]
      exact congrArg (F.map ((q).hom.app X) ≫ ·) h }
  left_inv d := by
    apply NatTrans.ext
    funext X
    let Y := reflected k P X
    change F.map ((q).hom.app X) ≫ d.app Y.obj ≫ inv ((q).hom.app Y.obj) = d.app X
    erw [← assoc, d.naturality ((q).hom.app X), assoc, ← idempotent k P X, IsIso.hom_inv_id, comp_id]
    rfl
  right_inv d := by
    apply NatTrans.ext
    funext X
    let f : X ⟶ reflected k P X.obj := P.homMk ((q).hom.app X.obj)
    change ((P.ι ⋙ F).map f ≫ d.app _) ≫ inv ((q).hom.app X.obj) = _
    erw [d.naturality, assoc, IsIso.hom_inv_id, comp_id]

section

variable (C : Type*) [Category* C]
    [FiniteTensorCategory k C] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]


open ModuleInternalHom

variable {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))

def restrictedIntegrand : P.FullSubcategoryᵒᵖ ⥤ P.FullSubcategory ⥤ C :=
  P.ι.op ⋙ integrand h (𝟭 M) ⋙ (Functor.whiskeringLeft _ _ _).obj P.ι

def restrictedEquiv (X : C) :
    ((X ⟶ (right k C M).obj T)) ≃ (P.ι ⋙ actionLeft M X ⟶ P.ι) :=
  (homEquiv k (adj k C M) X T).toEquiv.trans (restrictEquiv k P _)

def component (m : P.FullSubcategory) : (right k C M).obj T ⟶ H m.obj m.obj :=
  (actingHomEquiv (h m.obj m.obj) _).symm ((restrictedEquiv k P C _ (𝟙 _)).app m)

theorem component_eq {X : C} (v : X ⟶ (right k C M).obj T) (m : P.FullSubcategory) :
    actingHomEquiv (h m.obj m.obj) X (v ≫ component k P C h m) =
      (restrictedEquiv k P C X v).app m := by
  have e {U : C} (z : U ⟶ H m.obj m.obj) :
      actingHomEquiv (h m.obj m.obj) U z = z ⊵ₗ m.obj ≫ (h m.obj m.obj).eval :=
    (h m.obj m.obj).homEquiv_eq z
  rw [e,comp_actionHomLeft,assoc,← e,component,Equiv.apply_symm_apply]
  let d := ((adj k C M).counit.app T).hom
  change _ ≫ ((𝟙 _) ⊵ₗ m.obj ≫ d.app m.obj) ≫ inv ((q).hom.app m.obj) =
    (v ⊵ₗ m.obj ≫ d.app m.obj) ≫ inv ((q).hom.app m.obj)
  rw [id_actionHomLeft, id_comp, assoc (v ⊵ₗ m.obj)]

def restrictedWedge : Wedge (restrictedIntegrand k P C h) :=
  Wedge.mk ((right k C M).obj T) (component k P C h) fun i j f => by
    apply (actingHomEquiv (h i.obj j.obj) _).injective
    change actingHomEquiv _ _ (_ ≫ (functor (h i.obj)).map f.hom) =
      actingHomEquiv _ _ (_ ≫ precompose (h i.obj _) (h j.obj _) f.hom)
    erw [homEquiv_postcompose (h i.obj) f.hom, homEquiv_precompose, component, component,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ((restrictedEquiv k P C _ (𝟙 _)).naturality f).symm

def fromRestrictedWedge (w : Wedge (restrictedIntegrand k P C h)) : P.ι ⋙ actionLeft M w.pt ⟶ P.ι where
  app m := actingHomEquiv (h m.obj _) _ (w.ι m)
  naturality i j f := by
    have e := congrArg (actingHomEquiv (h i.obj j.obj) w.pt) (Wedge.condition w f)
    change actingHomEquiv _ _ (_ ≫ (functor (h i.obj)).map f.hom) =
      actingHomEquiv _ _ (_ ≫ precompose (h i.obj _) (h j.obj _) f.hom) at e
    erw [homEquiv_postcompose (h i.obj) f.hom, homEquiv_precompose] at e
    exact e.symm

/-- Formula (4.5). Restricting to the subcategory computes the reflector end. -/
def subcategoryLimit : IsLimit (restrictedWedge k P C h) := by
  refine Multifork.IsLimit.mk _ (fun w => (restrictedEquiv k P C w.pt).symm (fromRestrictedWedge k P C h w)) ?_ ?_
  · intro w i
    apply (actingHomEquiv (h i.obj i.obj) _).injective
    change actingHomEquiv _ _ (_ ≫ component k P C h i) = _
    rw [component_eq, Equiv.apply_symm_apply]
    rfl
  · intro w g e
    apply (restrictedEquiv k P C _).injective
    rw [Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext i
    rw [← component_eq]
    exact congrArg (actingHomEquiv (h i.obj _) w.pt) (e i)
/-- The comparison respects the individual projections, as in (4.8). -/
theorem reduction_component (m : P.FullSubcategory) :
    (right k C M).map q ≫ component k P C h m =
      projection h (adj k C M) (𝟙_ _) m.obj := by
  apply (actingHomEquiv (h m.obj m.obj) _).injective
  erw [component_eq,projection,Equiv.apply_symm_apply]
  let a := adj k C M
  have e := congrArg (fun f => f.hom.app m.obj) (a.counit.naturality q)
  change ((homEquiv k a _ T ((right k C M).map q)).app m.obj) =
    (a.counit.app (𝟙_ _)).hom.app m.obj ≫ (q).hom.app m.obj at e
  change (homEquiv k a _ T ((right k C M).map q)).app m.obj ≫ inv ((q).hom.app m.obj) = _
  erw [e,assoc,IsIso.hom_inv_id,comp_id]

end

end CatLib.ActionEnd
