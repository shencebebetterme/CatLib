/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:32:03 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.Descent

/-! # Galindo–Jones triples and the recovery theorem -/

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

section
variable [Abelian C] [MonoidalCategory C] [RigidCategory C] [MonoidalGroupAction G C]

/-- The three parameters of Galindo–Jones, Theorem 4.8. Equivariance is
written using h g = g t to avoid a particular spelling of conjugation. -/
structure Triple (G C : Type*) [Group G] [Category* C] [CategoricalGroupAction G C]
    [Abelian C] [MonoidalCategory C] [RigidCategory C] [MonoidalGroupAction G C] where
  E : ObjectProperty C
  closed : IsTensorSubcategory E
  stable : ∀ g : G, ∀ {X : C}, E X → E ((act C g).obj X)
  H : Subgroup G
  normal : H.Normal
  app : ∀ {h : G}, h ∈ H → ∀ {X : C}, E X → ((act C h).obj X ⟶ X)
  iso : ∀ {h : G} (a : h ∈ H) {X : C} (x : E X), IsIso (app a x)
  natural : ∀ {h : G} (a : h ∈ H) {X Y : C} (x : E X) (y : E Y) (f : X ⟶ Y),
    app a x ≫ f = (act C h).map f ≫ app a y
  mul : ∀ {h t : G} (a : h ∈ H) (b : t ∈ H) {X : C} (x : E X),
    (act C h).map (app b x) ≫ app a x = (mulIso C h t).hom.app X ≫ app (H.mul_mem a b) x
  unit : ∀ {h : G} (a : h ∈ H), app a closed.unit = η (act C h)
  tensor : ∀ {h : G} (a : h ∈ H) {X Y : C} (x : E X) (y : E Y),
    app a (closed.tensor x y) = δ (act C h) X Y ≫ (app a x ⊗ₘ app a y)
  equivariant : ∀ {h g t : G} (a : h ∈ H) (b : t ∈ H) (e : h*g = g*t) {X : C} (x : E X),
    (mulIso C h g).inv.app X ≫ app a (stable g x) =
      eqToHom (congrArg (fun s => (act C s).obj X) e) ≫
        (mulIso C g t).inv.app X ≫ (act C g).map (app b x)

attribute [instance] Triple.normal Triple.iso
attribute [reassoc] Triple.natural Triple.mul

/-- The equivariance maps must agree with the given trivialization on H. -/
def Triple.objects (T : Triple G C) : ObjectProperty D :=
  fun X => ∃ x : T.E X.obj, ∀ h (a : h ∈ T.H), (X.u h).hom = T.app a x

end

variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]
open carrierImage

/-- The canonical triple attached to a fusion subcategory. -/
def recover (hp : IsTensorSubcategory P) : Triple G C where
  E := carrierImage P
  closed := carrierImage_tensor k hp
  stable := fun g {_} x => carrierImage_invariant g x
  H := carrierKernel P
  normal := inferInstance
  app := fun {_} a {_} x => descend a x
  iso := fun {_} a {_} x => descend_iso a x
  natural := fun {_} a {_ _} x y f => descend_natural a x y f
  mul := fun {_ _} a b {_} x => descend_mul a b x
  unit := fun {_} a => descend_carrier a hp.unit
  tensor := fun {_} a {_ _} x y => descend_tensor a x y _ (fun _ _ => hp.tensor)
  equivariant := fun {_ _ _} a b e {_} x => descend_equivariant a b e x

variable [Fintype G] [CharZero k]

/-- Every fusion subcategory is cut out by the canonical triple. -/
theorem objects_recover (hp : IsTensorSubcategory P) : (recover k hp).objects = P := by
  ext X
  constructor
  · rintro ⟨x,hx⟩
    change carrierImage P X.obj at x
    apply (mem_iff_fixed_embedding k hp X).mpr
    refine ⟨witness x,mem x,(presentation x).i,inferInstance,?_⟩
    intro g hg
    have e : (X.u g).hom = descend hg x := hx g hg
    rw [conjugateCarrier,← descend_comp hg x (mem x),← e,Iso.inv_hom_id_assoc]
  · intro x
    exact ⟨mem_carrierImage x,fun _ h => (descend_carrier h x).symm⟩

end CatLib.EquivariantObject
