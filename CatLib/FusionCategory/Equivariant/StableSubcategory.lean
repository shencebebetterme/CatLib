/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:37:42 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.Dimension

/-! # Equivariant objects in an invariant fusion subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G C : Type*} [Group G] [Fintype G] [Category* C] [CategoricalGroupAction G C]
local notation "D" => EquivariantObject G C
variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]
variable {P : ObjectProperty C} (hp : IsTensorSubcategory P)
    (stable : ∀ g : G, ∀ {X : C}, P X → P ((act C g).obj X))
open carrierImage

include k in
omit [TensorGroupAction k G C] in
theorem carrier_top (X : C) : carrierImage (⊤ : ObjectProperty D) X :=
  ⟨(induction G C).obj X,True.intro,⟨⟨inductionι G X,inductionπ G X,inductionι_π G X⟩⟩⟩

include k hp stable in
/-- In the Galindo–Jones classification take the trivial subgroup. -/
def stableTriple : Triple G C where
  E := P
  closed := hp
  stable := stable
  H := ⊥
  normal := inferInstance
  app := fun {_} h {X} _ => descend ((bot_le : (⊥ : Subgroup G) ≤ carrierKernel (⊤ : ObjectProperty D)) h)
    (carrier_top (G := G) k X)
  iso := fun {_} _ {_} _ => descend_iso _ _
  natural := fun {_} _ {_ _} _ _ f => descend_natural _ _ _ f
  mul := fun {_ _} _ _ {_} _ => descend_mul _ _ _
  unit := fun {_} _ => descend_carrier _ (show (⊤ : ObjectProperty D) (𝟙_ D) from True.intro)
  tensor := fun {_} _ {_ _} _ _ => descend_tensor _ _ _ _ (fun _ _ _ _ => True.intro)
  equivariant := fun {_ _ _} _ _ e {_} _ => descend_equivariant _ _ e _

variable [IsAlgClosed k] [CharZero k] [Fintype (SimpleClass C)] [Fintype (SimpleClass (EquivariantObject G C))]

theorem fpDim_stable (S : ClosedSimpleClasses k C)
    (h : ∀ g : G, ∀ {X : C}, S.property X → S.property ((act C g).obj X)) :
    ∃ T : ClosedSimpleClasses k D, T.fpDim = Fintype.card G * S.fpDim := by
  let R := stableTriple k S.isTensor h
  refine ⟨(R.objects_tensorSubcategory k).simpleClasses,?_⟩
  have e : R.closed.simpleClasses (k := k) = S := by
    have a : (R.closed.simpleClasses (k := k)).property = S.property :=
      R.closed.simpleClasses_property
    exact le_antisymm ((ClosedSimpleClasses.property_le_iff ..).mp a.le)
      ((ClosedSimpleClasses.property_le_iff ..).mp a.ge)
  rw [R.fpDim_objects k,e,show R.H = ⊥ from rfl,Subgroup.index_bot,Nat.card_eq_fintype_card]

end CatLib.EquivariantObject
