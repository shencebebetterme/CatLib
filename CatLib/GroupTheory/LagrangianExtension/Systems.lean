/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:51:05 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Coordinates
public import CatLib.GroupTheory.LagrangianExtension.Generator
public import CatLib.GroupTheory.LagrangianExtension.Cokernel

/-! # The two Tate functors of the character group -/
@[expose] public section
noncomputable section
namespace CatLib.SelfDualExt
open SwapCohomology Multiplicative
universe u
variable {A B k : Type u} [CommGroup A] [CommGroup B] [Field k]
set_option backward.isDefEq.respectTransparency false

theorem modTwoMap_add {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (f g : X →+ Y) :
    modTwoMap (f+g) = modTwoMap f + modTwoMap g := by
  apply AddMonoidHom.ext
  intro x
  induction x using QuotientAddGroup.induction_on with | _ t => rfl

theorem modTwoMap_comp {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (g : Y →+ Z) (f : X →+ Y) (x : modTwo X) :
    modTwoMap (g.comp f) x = modTwoMap g (modTwoMap f x) := by
  induction x using QuotientAddGroup.induction_on with | _ t => rfl

theorem modTwoMap_id {X : Type*} [AddCommGroup X] :
    modTwoMap (AddMonoidHom.id X) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  induction x using QuotientAddGroup.induction_on with | _ t => rfl

def ofCharacters (k : Type u) [Field k]
    (F : ∀ (X : Type u) [AddCommGroup X], AddCommGrpCat.{u})
    (act : ∀ {X Y : Type u} [AddCommGroup X] [AddCommGroup Y],
      (X →+ Y) →+ (F X →+ F Y))
    (ident : ∀ {X : Type u} [AddCommGroup X], act (AddMonoidHom.id X) = AddMonoidHom.id _)
    (comp : ∀ {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      (g : Y →+ Z) (f : X →+ Y) (x : F X), act (g.comp f) x = act g (act f x)) :
    AdditiveInvariant.{u,u} where
  obj B _ _ := CommGrpCat.of (Multiplicative (F (Characters k B)))
  map {A B} _ _ _ _ := MonoidHom.mk' (fun f : A →* B =>
    (act (X := Characters k B) (Y := Characters k A) (dualMap k f)).toMultiplicative) (by
      intro f g
      have h : ∀ {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] (a b c : X →+ Y),
          (∀ x, a x = b x + c x) → act a = act b + act c :=
        fun a b c e => (congrArg act (show a = b + c from AddMonoidHom.ext e)).trans
          (map_add act b c)
      rw [h (X := Characters k B) (Y := Characters k A) (dualMap k (f*g))
        (dualMap k f) (dualMap k g) (fun χ => Additive.toMul.injective
          (MonoidHom.ext fun x => χ.toMul.map_mul (f x) (g x)))]
      rfl)
  id := by
    intro B _ _
    exact congrArg AddMonoidHom.toMultiplicative (ident (X := Characters k B))
  comp {X Y Z} _ _ _ _ _ _ g f x :=
    congrArg ofAdd (comp (X := Characters k Z) (Y := Characters k Y) (Z := Characters k X)
      (dualMap k f) (dualMap k g) (toAdd x))

def swapSystem (k : Type u) [Field k] : AdditiveInvariant.{u,u} :=
  ofCharacters k (fun X _ => AddCommGrpCat.of (H X)) onMaps
    SwapCohomology.induced_id SwapCohomology.induced_comp

def trivialSystem (k : Type u) [Field k] : AdditiveInvariant.{u,u} :=
  ofCharacters k (fun X _ => AddCommGrpCat.of (modTwo X))
    (AddMonoidHom.mk' modTwoMap modTwoMap_add) modTwoMap_id modTwoMap_comp

theorem torsion_card (L : Type*) [AddCommGroup L] [Finite L] :
    Nat.card (torsion L) = Nat.card (modTwo L) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (twice L).range))
  rw [← show (twice L).ker = torsion L from SetLike.ext fun x => Iff.rfl,
    AddSubgroup.card_ker_mul_card_range]
  exact (twice L).range.card_eq_card_quotient_mul_card_addSubgroup

end CatLib.SelfDualExt
