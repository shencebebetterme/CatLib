/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:59:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Idempotent
public import CatLib.TensorCategory.Module.ActionEnd.CentralQuotient
public import CatLib.TensorCategory.Module.RigidLineator

/-! # Reflecting onto a topologizing subcategory stable under the action -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open MonoidalOpposite DualModuleCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
attribute [local instance] endofunctorMonoidalCategory

variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]
variable (P : ObjectProperty M) [P.ContainsZero] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] [P.IsClosedUnderFiniteProducts]
variable {C : Type*} [Category* C] [FiniteTensorCategory k C]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
variable (stable : ∀ (X : C) (m : M), P m → P (X ⊙ₗ m))
local notation "T" => tau k P
local notation "q" => quotient k P
local notation "D" => DualModuleCategory C M k

def delta (X : C) (m : M) : (T).obj.obj (X ⊙ₗ m) ⟶ X ⊙ₗ (T).obj.obj m :=
  (factors k P (stable X _ (tau_mem k P m)) (X ⊴ₗ (q).hom.app m)).choose

omit [LinearModuleCategory C M k] in
@[reassoc] theorem delta_fac (X : C) (m : M) :
    (q).hom.app (X ⊙ₗ m) ≫ delta k P stable X m = X ⊴ₗ (q).hom.app m :=
  (factors k P (stable X _ (tau_mem k P m)) (X ⊴ₗ (q).hom.app m)).choose_spec

theorem quotient_natural {m n : M} (f : m ⟶ n) :
    (q).hom.app m ≫ (T).obj.map f = f ≫ (q).hom.app n := ((q).hom.naturality f).symm

@[instance_reducible] def tauOplax : (T).obj.OplaxLeftLinear C where
  δₗ := delta k P stable
  δₗ_naturality_left {X Y} f m := by
    apply (cancel_epi ((q).hom.app (X ⊙ₗ m))).mp
    rw [← assoc,quotient_natural,assoc,delta_fac,delta_fac_assoc,action_exchange]
    rfl
  δₗ_naturality_right X {m n} f := by
    apply (cancel_epi ((q).hom.app (X ⊙ₗ m))).mp
    rw [← assoc,quotient_natural,assoc,delta_fac,delta_fac_assoc,← actionHomRight_comp,
      ← actionHomRight_comp,quotient_natural]
  δₗ_associativity X Y m := by
    apply (cancel_epi ((q).hom.app ((X ⊗ Y) ⊙ₗ m))).mp
    rw [delta_fac_assoc,← assoc,quotient_natural,assoc,delta_fac_assoc,
      ← actionHomRight_comp,delta_fac]
    simp
    rfl
  δₗ_unitality_inv m := by
    apply (cancel_epi ((q).hom.app m)).mp
    rw [← assoc,quotient_natural,assoc,delta_fac]
    exact (actionUnitIso_inv_naturality ((q).hom.app m)).symm

def moduleTau : DualModuleCategory C M k :=
  letI := tauOplax k P stable
  mop ⟨{ toFunctor := (T).obj, linear := ModuleColineator.strong (C := C) (T).obj },(tau k P).property⟩

def moduleQuotient : 𝟙_ D ⟶ moduleTau k P stable := by
  refine (ObjectProperty.homMk (show ModuleFunctor.id C M ⟶
    (moduleTau k P stable).unmop.obj from ⟨(q).hom,?_⟩)).mop
  intro X m
  let := tauOplax k P stable
  let := ModuleColineator.strong (C := C) (T).obj
  change 𝟙 _ ≫ (q).hom.app (X ⊙ₗ m) = X ⊴ₗ (q).hom.app m ≫ μₗ (T).obj X m
  rw [id_comp,← delta_fac k P stable,assoc]
  have e : delta k P stable X m ≫ μₗ (T).obj X m = 𝟙 _ :=
    δₗ_comp_μₗ (T).obj X m
  rw [e,comp_id]


omit [FiniteAbelianCategory k M] [LinearModuleCategory C M k] in
theorem dual_epi {X Y : DualModuleCategory C M k} (f : X ⟶ Y)
    (h : ∀ m, Epi (f.unmop.hom.hom.app m)) : Epi f where
  left_cancellation {Z} g l e := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    exact (cancel_epi (f.unmop.hom.hom.app m)).mp
      (congrArg (fun t => t.unmop.hom.hom.app m) e)

omit [FiniteAbelianCategory k M] [LinearModuleCategory C M k] in
theorem dual_iso {X Y : DualModuleCategory C M k} (f : X ⟶ Y)
    (h : ∀ m, IsIso (f.unmop.hom.hom.app m)) : IsIso f := by
  let := NatIso.isIso_of_isIso_app f.unmop.hom.hom
  let i := asIso f.unmop.hom.hom
  let j := ModuleFunctor.isoMk (F := X.unmop.obj) (G := Y.unmop.obj) i
    f.unmop.hom.comm (IsModuleNatTrans.inv (C := C) i f.unmop.hom.comm)
  let u : X ≅ Y := (ObjectProperty.isoMk (rightExactModuleFunctor C M M k) j).mop
  exact u.isIso_hom

instance moduleQuotient_epi : Epi (moduleQuotient k P stable) :=
  dual_epi k _ (fun m => quotient_app_epi k P m)

instance moduleQuotient_iso :
    IsIso (moduleQuotient k P stable ▷ moduleTau k P stable) :=
  dual_iso k _ (fun m => quotient_iso k P (tau_mem k P m))

def quotientMon : Mon (DualModuleCategory C M k) :=
  { X := moduleTau k P stable, mon := idempotentMon (moduleQuotient k P stable) }

omit [LinearModuleCategory C M k] in
theorem whisker_quotient_epi (X : DualModuleCategory C M k) :
    Epi (X ◁ MonObj.one (X := (quotientMon k P stable).X)) := by
  apply dual_epi k
  intro m
  let : PreservesFiniteColimits X.unmop.obj.toFunctor := X.unmop.property.1
  let : X.unmop.obj.toFunctor.Linear k := X.unmop.property.2
  let := NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels X.unmop.obj.toFunctor
  change Epi (X.unmop.obj.toFunctor.map ((q).hom.app m))
  infer_instance

attribute [local instance] actionLeft_preservesFiniteColimits additiveRight
local notation "J" => centerAction (C := C) (M := M) (k := k)

/-- Theorem 4.9 for any action-stable topologizing subcategory. -/
def subcategoryAlgebra : CommMon (Center C) := by
  let a := liftAdj k C M
  letI := reverseBraiding (Center D)
  letI : (J).Braided := centerActionBraided k C M
  let := commutative_induced (J) a (quotientMon k P stable)
    (fun X => whisker_quotient_epi k P stable ((J).obj X).1)
  exact CommMon.mk (induced a (quotientMon k P stable)).X

theorem subcategoryAlgebra_obj :
    (subcategoryAlgebra k P stable).X.1 = (right k C M).obj (tau k P) := rfl

end CatLib.ActionEnd
