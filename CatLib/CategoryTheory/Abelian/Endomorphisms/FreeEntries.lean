/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:10:15 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.Regular

/-! # Maps from the relative generator into a free object

The composite endofunctor of modules preserves colimits in the copower
setting. Each map from the generator is therefore a finite sum of entries
`a ≫ L.map x`. No freeness or finite generation of the module is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
variable {R : Type u} [Ring R] {C D : Type*} [Category* C] [Category.{u} D] [Abelian C] [Abelian D]
  {L : ModuleCat.{u} R ⥤ C} {U : C ⥤ ModuleCat.{u} R} {H J : C ⥤ D}
local notation "M" => ModuleCat.of R R
local notation "P" => CategoryTheory.Functor.obj L (M)

open ModuleEilenbergWatts

theorem entry_induction (T : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [T.Additive]
    [PreservesColimitsOfSize.{u,u} T] {X : ModuleCat.{u} R} (p : T.obj X → Prop)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (entry : ∀ (a : T.obj (M)) (x : (M) ⟶ X), p (T.map x a)) (v : T.obj X) : p v := by
  let S : Submodule R (T.obj X) := {
    carrier := {y | ∀ r : R, p (r • y)}
    zero_mem' := fun r => by rw [smul_zero]; exact zero
    add_mem' := fun {x y} hx hy r => by rw [smul_add]; exact add _ _ (hx r) (hy r)
    smul_mem' := fun c y h r => by rw [← mul_smul]; exact h _ }
  let q : T.obj X ⟶ ModuleCat.of R (T.obj X ⧸ S) := ModuleCat.ofHom S.mkQ
  have z : q = 0 := by
    apply regular_ext
    intro x
    rw [comp_zero]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero S).mpr ?_
    change ∀ r : R, p (r • T.map x a)
    intro r
    exact (congrArg p (map_smul (T.map x).hom r a)) ▸ entry (r • a) x
  have hv : v ∈ S :=
    (Submodule.Quotient.mk_eq_zero S).mp (congrArg (fun g => g.hom v) z)
  simpa only [one_smul] using hv 1

theorem free_entry_induction (a : L ⊣ U) [L.Additive] [U.Additive]
    [PreservesColimitsOfSize.{u,u} (L ⋙ U)] {X : ModuleCat.{u} R}
    (p : ((P) ⟶ L.obj X) → Prop)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (entry : ∀ (r : (P) ⟶ (P)) (x : (M) ⟶ X), p (r ≫ L.map x))
    (f : (P) ⟶ L.obj X) : p f := by
  let e (V : ModuleCat.{u} R) (v : (L ⋙ U).obj V) :=
    (a.homEquiv (M) (L.obj V)).symm (element v)
  let v := a.homEquiv (M) (L.obj X) f
  have ev : e X (v (1 : R)) = f := by
    have m : element (v (1 : R)) = v :=
      ModuleCat.hom_ext (LinearMap.ext_ring (one_smul R _))
    exact (congrArg (a.homEquiv _ _).symm m).trans ((a.homEquiv _ _).symm_apply_apply f)
  rw [← ev]
  apply entry_induction (L ⋙ U) (fun z => p (e X z))
  · have h : element (0 : (L ⋙ U).obj X) = 0 :=
      ModuleCat.hom_ext (LinearMap.ext fun r => smul_zero r)
    simp only [e, h, Adjunction.homEquiv_symm_apply, CategoryTheory.Functor.map_zero, zero_comp]
    exact zero
  · intro x y hx hy
    have h : element (x + y) = element x + element y :=
      ModuleCat.hom_ext (LinearMap.ext fun r => smul_add r x y)
    simp only [e, h, Adjunction.homEquiv_symm_apply, CategoryTheory.Functor.map_add, Preadditive.add_comp]
    exact add _ _ hx hy
  · intro z x
    have h : e X ((L ⋙ U).map x z) = e (M) z ≫ L.map x := by
      apply (a.homEquiv _ _).injective
      dsimp only [e]
      rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ModuleCat.hom_ext (LinearMap.ext fun r => (map_smul (U.map (L.map x)).hom r z).symm)
    rw [h]
    exact entry _ x

end CatLib.Endomorphisms
