/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:51:03 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.HomFrom


/-! # Representing contravariant module-valued functors by Hom

Opposite arrows turn the right action on the adjoint value into a
left action on the coefficient. This action commutes with the input
ring action when the source is a module category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Watts
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {S R : Type u} [Ring S] [Ring R]
  {C : Type v} [Category.{u} C] [Preadditive C]

variable (B : C) (ρ : S →+* End B)

/-- Maps into an object with left S-action, with scalar multiplication by
postcomposition. -/
abbrev homTo : Cᵒᵖ ⥤ ModuleCat.{u} S :=
  preadditiveYonedaObj B ⋙ ModuleCat.restrictScalars ρ

theorem homTo_smul (X : C) (f : X ⟶ B) (a : S) :
    (a • (show (homTo B ρ).obj (op X) from f) : (homTo B ρ).obj (op X)) =
      f ≫ (ρ a).asHom := rfl

theorem homTo_map {X Y : C} (g : X ⟶ Y) (f : Y ⟶ B) :
    (homTo B ρ).map g.op f = g ≫ f := rfl

theorem homTo_continuous : Continuous (homTo B ρ) := by
  have : PreservesLimits (homTo B ρ) := by
    have : PreservesLimits (homTo B ρ ⋙ forget _) :=
      inferInstanceAs (PreservesLimits (yoneda.obj B))
    exact preservesLimits_of_reflects_of_preserves (homTo B ρ) (forget _)
  exact ⟨inferInstance, fun _ => inferInstance⟩

variable (L : ModuleCat.{u} S ⥤ Cᵒᵖ) [L.Additive]

/-- Left S-action on the representing object of the presheaf. -/
def leftAction : S →+* End (L.obj (regular S)).unop where
  toFun a := End.of (L.map (rmul a)).unop
  map_one' := by rw [rmul_one, L.map_id]; rfl
  map_mul' x y := by rw [rmul_mul, L.map_comp]; rfl
  map_zero' := by rw [rmul_zero, L.map_zero]; rfl
  map_add' x y := by rw [rmul_add, L.map_add]; rfl

variable {L} {F : Cᵒᵖ ⥤ ModuleCat.{u} S} (adj : L ⊣ F)

def homToEquiv (X : Cᵒᵖ) :
    (homTo (L.obj (regular S)).unop (leftAction L)).obj X ≃ₗ[S] F.obj X where
  toFun f := adj.homEquiv (regular S) X (Quiver.Hom.op f) (1 : S)
  invFun x := ((adj.homEquiv (regular S) X).symm (ModuleEilenbergWatts.element x)).unop
  left_inv f := by
    change ((homFromEquiv adj X).symm (homFromEquiv adj X (Quiver.Hom.op f))).unop = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  right_inv x := (homFromEquiv adj X).apply_symm_apply x
  map_add' f g := map_add (homFromEquiv adj X) (Quiver.Hom.op f) (Quiver.Hom.op g)
  map_smul' a f := map_smul (homFromEquiv adj X) a
    (show (homFrom (L.obj (regular S)) (rightAction L)).obj X from Quiver.Hom.op f)

def homToIso : homTo (L.obj (regular S)).unop (leftAction L) ≅ F :=
  NatIso.ofComponents (fun X => (homToEquiv adj X).toModuleIso) (by
    intro X Y g
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun f => ?_
    change adj.homEquiv (regular S) Y (Quiver.Hom.op f ≫ g) (1 : S) =
      F.map g (adj.homEquiv (regular S) X (Quiver.Hom.op f) (1 : S))
    rw [adj.homEquiv_naturality_right]
    rfl)

theorem homTo_iff [HasLimits Cᵒᵖ] [WellPowered.{u} Cᵒᵖ] [HasSeparator C]
    [HasZeroObject C] (G : Cᵒᵖ ⥤ ModuleCat.{u} S) :
    Continuous G ↔ ∃ (B : C) (ρ : S →+* End B), Nonempty (G ≅ homTo B ρ) := by
  constructor
  · intro h
    have := h.additive
    have := (right_iff G).mpr h
    let a := Adjunction.ofIsRightAdjoint G
    have := a.left_adjoint_additive
    exact ⟨_,_,⟨(homToIso a).symm⟩⟩
  · rintro ⟨B,ρ,⟨e⟩⟩
    rw [continuous_iff]
    have := (continuous_iff _).mp (homTo_continuous B ρ)
    exact preservesLimits_of_natIso e.symm

theorem contravariant (G : (ModuleCat.{u} R)ᵒᵖ ⥤ ModuleCat.{u} S) :
    Continuous G ↔ ∃ (B : ModuleCat.{u} R) (ρ : S →+* End B), Nonempty (G ≅ homTo B ρ) :=
  homTo_iff G

end CatLib.Watts
