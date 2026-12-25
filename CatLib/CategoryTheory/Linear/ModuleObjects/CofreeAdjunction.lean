/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:46:36 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Cofree

/-! # The right adjoint of the forgetful functor on module objects
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

namespace DualFamily
variable (p : DualFamily k K) [HasFiniteBiproducts C] [HasCokernels C]
  {X Y : C} {M : ModuleObjects k K C}

def coinduceHom (f : M.obj ⟶ X) : M.obj ⟶ p.dual.obj X :=
  p.collect ((Linear.rightComp k _ f).comp
    ((End.linearEquiv (R := k)).toLinearMap.comp M.ρ.toLinearMap))

@[reassoc] theorem coinduceHom_ev (f : M.obj ⟶ X) (a : K) :
    p.coinduceHom (M := M) f ≫ p.ev X a = (M.ρ a).asHom ≫ f := p.collect_ev _ _

def coinduce (f : M.obj ⟶ X) : M ⟶ p.cofreeObj X :=
  ⟨p.coinduceHom (M := M) f, fun a => by
    apply p.ev_ext
    intro b
    change _ = (_ ≫ p.shift X a) ≫ _
    rw [assoc, coinduceHom_ev, assoc, shift_ev, coinduceHom_ev,
      map_mul, End.mul_asHom, assoc]⟩

@[reassoc] theorem coinduce_ev (f : M.obj ⟶ X) (a : K) :
    hom (p.coinduce (M := M) f) ≫ p.ev X a = (M.ρ a).asHom ≫ f :=
  p.coinduceHom_ev f a

@[reassoc] theorem coinduce_ev_one (f : M.obj ⟶ X) :
    hom (p.coinduce (M := M) f) ≫ p.ev X 1 = f := by
  rw [coinduce_ev, map_one, End.one_asHom, id_comp]

@[reassoc] theorem hom_ev (f : M ⟶ p.cofreeObj X) (a : K) :
    (M.ρ a).asHom ≫ hom f ≫ p.ev X 1 = hom f ≫ p.ev X a := by
  rw [comm_assoc]
  change _ ≫ p.shift X a ≫ _ = _
  rw [shift_ev, one_mul]

def cofreeHom (M : ModuleObjects k K C) (X : C) : (M.obj ⟶ X) ≃ (M ⟶ p.cofreeObj X) where
  toFun := p.coinduce
  invFun f := hom f ≫ p.ev X 1
  left_inv f := p.coinduce_ev_one f
  right_inv f := ext (p.ev_ext (fun v => by rw [coinduce_ev, hom_ev]))

variable (C) in
/-- For every finite projective ground algebra, the right adjoint is the
copower by its linear dual, or equivalently the power by the algebra itself. -/
def coadjunction : forget k K C ⊣ p.cofree C :=
  Adjunction.mkOfHomEquiv {
    homEquiv := p.cofreeHom
    homEquiv_naturality_left_symm := fun _ _ => assoc _ _ _
    homEquiv_naturality_right := by
      intro M X Y f g
      apply ext
      apply p.ev_ext
      intro v
      change hom (p.coinduce (M := M) (f ≫ g)) ≫ _ =
        (hom (p.coinduce (M := M) f) ≫ p.dual.map g) ≫ _
      rw [coinduce_ev, assoc, map_ev, coinduce_ev_assoc] }

end DualFamily

end CatLib.ModuleObjects
