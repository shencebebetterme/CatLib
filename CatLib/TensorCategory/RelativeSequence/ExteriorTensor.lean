/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:03:32 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.ExteriorRight

/-! # Tensor and unit comparisons for exterior right translations -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C M : Type*} {N : Type (max (v+1) l)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
local notation "J" => T.tensor.obj
local notation "U" => 𝟙_ C

local notation "R" => act T
local notation "rexN" => rightExactLinear k N N

def extend {F G : N ⥤ N} (f : rexN F) (g : rexN G) (e : (J) ⋙ F ≅ (J) ⋙ G) : F ≅ G where
  hom := T.extendHom f g e.hom
  inv := T.extendHom g f e.inv
  hom_inv_id := T.hom_ext f f fun a => by
    rw [NatTrans.comp_app,extendHom_app,extendHom_app,e.hom_inv_id_app]; rfl
  inv_hom_id := T.hom_ext g g fun a => by
    rw [NatTrans.comp_app,extendHom_app,extendHom_app,e.inv_hom_id_app]; rfl


def pureUnit : (J) ⋙ 𝟭 N ≅ (J) ⋙ (R).obj (U) :=
  (NatIso.ofComponents (F := (J) ⋙ 𝟭 N) (G := (pure T).obj (U))
    (fun p => (J).mapIso ((ρ_ p.1).symm.prod (Iso.refl p.2))) (by
      intro p q f
      change (J).map _ ≫ (J).map _ = (J).map _ ≫ (J).map _
      rw [← (J).map_comp,← (J).map_comp]
      congr 1
      ext <;> simp [pair])) ≪≫ (pureIso T (U)).symm

def pureMul (X Y : C) : (J) ⋙ ((R).obj X ⋙ (R).obj Y) ≅ (J) ⋙ (R).obj (X ⊗ Y) :=
  (NatIso.ofComponents (F := (J) ⋙ ((R).obj X ⋙ (R).obj Y)) (G := (pure T).obj (X ⊗ Y))
    (fun p => ((R).obj Y).mapIso (comp T p.1 X p.2) ≪≫ comp T (p.1 ⊗ X) Y p.2 ≪≫
      (J).mapIso ((α_ p.1 X Y).prod (Iso.refl p.2))) (by
      rintro ⟨a,m⟩ ⟨b,n⟩ ⟨f,g⟩
      change ((R).obj Y).map (((R).obj X).map ((J).map (f ×ₘ g))) ≫
        ((R).obj Y).map (comp T b X n).hom ≫ (comp T (b ⊗ X) Y n).hom ≫
          (J).map ((α_ b X Y).hom ×ₘ 𝟙 n) =
        (_ ≫ _ ≫ (J).map ((α_ a X Y).hom ×ₘ 𝟙 m)) ≫ (J).map ((f ▷ (X ⊗ Y)) ×ₘ g)
      rw [← ((R).obj Y).map_comp_assoc,comp_map,((R).obj Y).map_comp,
        Category.assoc,comp_map_assoc]
      simp only [Category.assoc,← (J).map_comp]
      congr 3
      ext <;> simp)) ≪≫ (pureIso T (X ⊗ Y)).symm

def unit : 𝟭 N ≅ (R).obj (U) :=
  extend T ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩ (rex T _) (pureUnit T)

def mul (X Y : C) : (R).obj X ⋙ (R).obj Y ≅ (R).obj (X ⊗ Y) :=
  extend T (rightExactLinear_comp k N (rex T X) (rex T Y)) (rex T _) (pureMul T X Y)


@[reassoc] theorem unit_app (a : C) (m : M) :
    (unit T).hom.app ((J).obj (a,m)) ≫ (comp T a (U) m).hom =
      (J).map ((ρ_ a).inv ×ₘ 𝟙 m) := by
  unfold unit extend
  dsimp only
  rw [extendHom_app]
  change ((J).map ((ρ_ a).inv ×ₘ 𝟙 m) ≫ (comp T a (U) m).inv) ≫ _ = _
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]

@[reassoc] theorem mul_app (a X Y : C) (m : M) :
    (mul T X Y).hom.app ((J).obj (a,m)) ≫ (comp T a (X ⊗ Y) m).hom =
      ((R).obj Y).map (comp T a X m).hom ≫ (comp T (a ⊗ X) Y m).hom ≫
        (J).map ((α_ a X Y).hom ×ₘ 𝟙 m) := by
  unfold mul extend
  dsimp only
  rw [extendHom_app]
  change (_ ≫ (comp T a (X ⊗ Y) m).inv) ≫ _ = _
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

end CatLib.RelativeSequence.ExteriorRight
