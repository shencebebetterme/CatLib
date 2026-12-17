/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:32:54 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.Triple

/-! # The fusion subcategory defined by an equivariant trivialization -/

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
variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]
namespace Triple
variable (T : Triple G C)

theorem objects_unit : T.objects (𝟙_ D) :=
  ⟨T.closed.unit,fun _ a => (T.unit a).symm⟩

theorem objects_tensor {X Y : D} (x : T.objects X) (y : T.objects Y) : T.objects (X ⊗ Y) := by
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  refine ⟨T.closed.tensor x y,?_⟩
  intro h a
  change δ (act C h) X.obj Y.obj ≫ ((X.u h).hom ⊗ₘ (Y.u h).hom) = T.app a (T.closed.tensor x y)
  rw [T.tensor,hx h a,hy h a]

theorem objects_retract {X Y : D} (r : Retract X Y) (y : T.objects Y) : T.objects X := by
  obtain ⟨y,hy⟩ := y
  let x := T.closed.of_retract (r.map (forget G C)) y
  refine ⟨x,?_⟩
  intro h a
  let : Mono r.i.hom := mono_of_mono_fac
    (show r.i.hom ≫ r.r.hom = 𝟙 X.obj from congrArg Hom.hom r.retract)
  apply (cancel_mono r.i.hom).mp
  rw [r.i.comm,T.natural a x y,hy h a]

theorem objects_sum {n : ℕ} (V : Fin n → D) (v : ∀ i, T.objects (V i)) :
    T.objects (⨁ V) := by
  choose x hx using v
  let e := (forget G C).mapBiproduct V
  let z : T.E (⨁ V).obj := T.closed.of_retract (Retract.ofIso e)
    (T.closed.sum (fun i => (V i).obj) x)
  refine ⟨z,?_⟩
  intro h a
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro i
  have proj : e.hom ≫ biproduct.π ((forget G C).obj ∘ V) i = (biproduct.π V i).hom := by
    dsimp only [e]
    erw [Functor.mapBiproduct_hom,biproduct.lift_π]
    rfl
  rw [Category.assoc,Category.assoc,proj,Hom.comm,T.natural a z (x i),hx i h a]

variable [Fintype G] [CharZero k] [IsAlgClosed k]

/-- The compatible objects form a fusion subcategory. Closure under duals
follows from finite generation by positive tensor powers. -/
theorem objects_tensorSubcategory : IsTensorSubcategory T.objects := by
  apply isTensorSubcategory_of_subquotients_tensor k
  · let := FusionCategory.simpleUnit k (C := D)
    exact ⟨𝟙_ D,T.objects_unit k,fun z => id_nonzero _ (z.eq_of_src _ _)⟩
  · exact T.objects_sum k
  · exact fun h y => T.objects_retract k (h.exists_retract k).some y
  · exact fun x y => T.objects_tensor k x y

end Triple
end CatLib.EquivariantObject
