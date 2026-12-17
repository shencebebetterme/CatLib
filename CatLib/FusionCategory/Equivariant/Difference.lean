/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:34:30 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.Compatible

/-! # Comparing the actual and prescribed equivariance maps -/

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
variable [Abelian C] [MonoidalCategory C] [RigidCategory C] [MonoidalGroupAction G C]
namespace Triple
variable (T : Triple G C) {X : EquivariantObject G C} (x : T.E X.obj)

/-- The discrepancy between the two H-structures, as an automorphism
of the underlying object. Its fixed part consists of compatible vectors. -/
def difference (h : T.H) : X.obj ⟶ X.obj :=
  (X.u h.val).inv ≫ T.app h.property x

instance difference_iso (h : T.H) : IsIso (T.difference (X := X) x h) := by
  unfold difference
  infer_instance

@[reassoc] theorem u_difference (h : T.H) :
    (X.u h.val).hom ≫ T.difference (X := X) x h = T.app h.property x := by
  rw [difference,Iso.hom_inv_id_assoc]

theorem difference_mul (h t : T.H) :
    T.difference (X := X) x h ≫ T.difference (X := X) x t =
      T.difference (X := X) x (h*t) := by
  apply (cancel_epi ((act C h.val).map (X.u t.val).hom ≫ (X.u h.val).hom)).mp
  have d : (X.u (h.val*t.val)).hom ≫ T.difference (X := X) x (h*t) =
      T.app (T.H.mul_mem h.property t.property) x := T.u_difference x (h*t)
  conv_rhs => rw [X.mul, Category.assoc,d]
  rw [Category.assoc,T.u_difference_assoc,← Category.assoc,
    ← T.natural h.property (T.stable t.val x) x, Category.assoc,T.u_difference,
    T.natural h.property (T.stable t.val x) x,T.mul]

@[simp] theorem difference_one : T.difference (X := X) x 1 = 𝟙 X.obj := by
  apply (cancel_epi (T.difference (X := X) x 1)).mp
  rw [difference_mul,mul_one,Category.comp_id]

theorem difference_conj (h t : T.H) (g : G) (e : h.val*g = g*t.val) :
    cc g X X (T.difference (X := X) x t) = T.difference (X := X) x h := by
  have m (i j : G) : (X.u (i*j)).hom =
      (mulIso C i j).inv.app X.obj ≫ (act C i).map (X.u j).hom ≫ (X.u i).hom := by
    rw [X.mul,Iso.inv_hom_id_app_assoc]
  apply (cancel_epi (X.u (h.val*g)).hom).mp
  conv_rhs =>
    rw [m, Category.assoc,Category.assoc,T.u_difference,
      ← T.natural h.property (T.stable g x) x,← Category.assoc,T.equivariant h.property t.property e x]
  conv_lhs =>
    rw [← CategoricalGroupAction.eqToHom_comp e (fun i => (X.u i).hom),m,conjugateCarrier]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc,T.u_difference]

def conjugate (g : G) : Equiv.Perm T.H where
  toFun h := ⟨g*h.val*g⁻¹,T.normal.conj_mem _ h.property g⟩
  invFun h := ⟨g⁻¹*h.val*g,by simpa using T.normal.conj_mem _ h.property g⁻¹⟩
  left_inv h := by apply Subtype.ext; dsimp; group
  right_inv h := by apply Subtype.ext; dsimp; group

variable [Fintype G]

/-- Sum over H. Equivariance of the trivialization makes this an actual
endomorphism in the equivariantization. -/
def traceMap : X ⟶ X where
  hom := ∑ h : T.H, T.difference (X := X) x h
  comm g := by
    have e : cc g X X (∑ t : T.H, T.difference (X := X) x t) =
        ∑ h : T.H, T.difference (X := X) x h := by
      trans ∑ t : T.H, cc g X X (T.difference (X := X) x t)
      · simp only [conjugateCarrier,Functor.map_sum,Preadditive.sum_comp,Preadditive.comp_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (T.conjugate g) (T.difference (X := X) x))
      apply Finset.sum_congr rfl
      intro t _
      exact T.difference_conj x _ t g (by simp [conjugate])
    exact ((X.u g).inv_comp_eq.mp e).symm

theorem traceMap_difference (h : T.H) :
    (T.traceMap (X := X) x).hom ≫ T.difference (X := X) x h = (T.traceMap (X := X) x).hom := by
  simp only [traceMap,Preadditive.sum_comp,difference_mul]
  exact Equiv.sum_comp (Equiv.mulRight h) (T.difference (X := X) x)

end Triple
end CatLib.EquivariantObject
