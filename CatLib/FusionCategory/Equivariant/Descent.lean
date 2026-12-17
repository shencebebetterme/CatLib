/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:30:44 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.CarrierImage

/-! # Descending the restricted action to direct summands -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
local notation "D" => EquivariantObject G C
local notation "cc" => conjugateCarrier
open Functor.OplaxMonoidal
variable {P : ObjectProperty (EquivariantObject G C)}

namespace carrierImage

def witness {X : C} (x : carrierImage P X) : D := x.choose
theorem mem {X : C} (x : carrierImage P X) : P (witness x) := x.choose_spec.1
def presentation {X : C} (x : carrierImage P X) : Retract X (witness x).obj :=
  x.choose_spec.2.some

/-- The restricted structure map is uniquely determined by all arrows
to carriers. This formula makes a single choice of retract. -/
def descend {h : G} (_ : h ∈ carrierKernel P) {X : C} (x : carrierImage P X) :
    (act C h).obj X ⟶ X :=
  (act C h).map (presentation x).i ≫ ((witness x).u h).hom ≫ (presentation x).r

variable {h : G} (a : h ∈ carrierKernel P) {X Y : C}

@[reassoc] theorem descend_comp (x : carrierImage P X) {Z : D} (z : P Z) (f : X ⟶ Z.obj) :
    descend a x ≫ f = (act C h).map f ≫ (Z.u h).hom := by
  have e := (mem_carrierKernel_iff P h).mp a _ _ (mem x) z ((presentation x).r ≫ f)
  rw [descend,Category.assoc,Category.assoc,e,← Category.assoc,← Functor.map_comp,
    Retract.retract_assoc]

theorem descend_carrier {Z : D} (z : P Z) : descend a (mem_carrierImage z) = (Z.u h).hom := by
  have e := descend_comp a (mem_carrierImage z) z (𝟙 Z.obj)
  rwa [Category.comp_id, (act C h).map_id, Category.id_comp] at e

@[reassoc] theorem descend_natural (x : carrierImage P X) (y : carrierImage P Y) (f : X ⟶ Y) :
    descend a x ≫ f = (act C h).map f ≫ descend a y := by
  apply (cancel_mono (presentation y).i).mp
  rw [Category.assoc,Category.assoc,descend_comp a x (mem y),descend_comp a y (mem y),
    Functor.map_comp,Category.assoc]

instance descend_iso (x : carrierImage P X) : IsIso (descend a x) := by
  let r := presentation x
  let Z := witness x
  refine ⟨⟨r.i ≫ (Z.u h).inv ≫ (act C h).map r.r,?_,?_⟩⟩
  · rw [descend_comp_assoc a x (mem x),Iso.hom_inv_id_assoc,← Functor.map_comp,r.retract,
      (act C h).map_id]
  · rw [Category.assoc,Category.assoc,← descend_natural a (mem_carrierImage (mem x)) x,
      descend_carrier a (mem x),Iso.inv_hom_id_assoc,r.retract]

theorem descend_mul {t : G} (b : t ∈ carrierKernel P) (x : carrierImage P X) :
    (act C h).map (descend b x) ≫ descend a x =
      (mulIso C h t).hom.app X ≫ descend ((carrierKernel P).mul_mem a b) x := by
  apply (cancel_mono (presentation x).i).mp
  rw [Category.assoc,Category.assoc,descend_comp a x (mem x),
    descend_comp _ x (mem x),← Category.assoc,← Functor.map_comp,descend_comp b x (mem x),
    Functor.map_comp, Category.assoc, EquivariantObject.mul]
  exact (mulIso C h t).hom.naturality_assoc _ _

theorem descend_equivariant {g t : G} (b : t ∈ carrierKernel P) (e : h*g = g*t)
    (x : carrierImage P X) :
    (mulIso C h g).inv.app X ≫ descend a (carrierImage_invariant g x) =
      eqToHom (congrArg (fun s => (act C s).obj X) e) ≫
        (mulIso C g t).inv.app X ≫ (act C g).map (descend b x) := by
  let i := (presentation x).i
  let Z := witness x
  apply (cancel_mono ((act C g).map i ≫ (Z.u g).hom)).mp
  simp only [Category.assoc]
  rw [descend_comp a _ (mem x),Functor.map_comp,Category.assoc,EquivariantObject.mul,
    ← Category.assoc ((act C g).map (descend b x)),← Functor.map_comp,descend_comp b x (mem x),
    Functor.map_comp,Category.assoc,EquivariantObject.mul]
  have step (l m : G) : (mulIso C l m).inv.app X ≫ (act C l).map ((act C m).map i) ≫
      (mulIso C l m).hom.app Z.obj ≫ (Z.u (l*m)).hom = (act C (l*m)).map i ≫ (Z.u (l*m)).hom := by
    rw [← Functor.comp_map,← NatTrans.naturality_assoc,Iso.inv_hom_id_app_assoc]
  rw [step,step,CategoricalGroupAction.eqToHom_comp e (fun s => (act C s).map i ≫ (Z.u s).hom)]

variable [MonoidalCategory C] [MonoidalGroupAction G C]

theorem descend_tensor (x : carrierImage P X) (y : carrierImage P Y)
    (xy : carrierImage P (X ⊗ Y)) (cl : ∀ U V : D, P U → P V → P (U ⊗ V)) :
    descend a xy = δ (act C h) X Y ≫ (descend a x ⊗ₘ descend a y) := by
  let i := (presentation x).i
  let j := (presentation y).i
  let r : Retract (X ⊗ Y) ((witness x).obj ⊗ (witness y).obj) :=
    ⟨i ⊗ₘ j,(presentation x).r ⊗ₘ (presentation y).r,by
      simp only [i,j,tensorHom_comp_tensorHom,Retract.retract,id_tensorHom_id]⟩
  let : Mono r.i := mono_of_mono_fac r.retract
  apply (cancel_mono r.i).mp
  change _ ≫ (i ⊗ₘ j) = _ ≫ (i ⊗ₘ j)
  rw [descend_comp a xy (cl _ _ (mem x) (mem y)),Category.assoc,tensorHom_comp_tensorHom,
    descend_comp a x (mem x), descend_comp a y (mem y), ← tensorHom_comp_tensorHom,
    ← Category.assoc,δ_natural,Category.assoc]
  rfl

end carrierImage
end CatLib.EquivariantObject
