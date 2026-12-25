/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:49:56 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.Regular


/-! # Representing covariant module-valued functors by Hom

The coefficient is the left adjoint evaluated on the regular module
of the output ring. The scalar action on maps is precomposition with
the right action on this coefficient.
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

variable (B : C) (ρ : S →+* (End B)ᵐᵒᵖ)

/-- The Hom functor from a right S-object. -/
abbrev homFrom : C ⥤ ModuleCat.{u} S :=
  preadditiveCoyonedaObj B ⋙ ModuleCat.restrictScalars ρ

theorem homFrom_smul (X : C) (f : B ⟶ X) (a : S) :
    (a • (show (homFrom B ρ).obj X from f) : (homFrom B ρ).obj X) =
      (ρ a).unop.asHom ≫ f := rfl

theorem homFrom_map {X Y : C} (g : X ⟶ Y) (f : B ⟶ X) :
    (homFrom B ρ).map g f = f ≫ g := rfl

theorem homFrom_continuous : Continuous (homFrom B ρ) := by
  have : PreservesLimits (homFrom B ρ) := by
    have : PreservesLimits (homFrom B ρ ⋙ forget _) :=
      inferInstanceAs (PreservesLimits (coyoneda.obj (op B)))
    exact preservesLimits_of_reflects_of_preserves (homFrom B ρ) (forget _)
  exact ⟨inferInstance, fun _ => inferInstance⟩

variable {L : ModuleCat.{u} S ⥤ C} {F : C ⥤ ModuleCat.{u} S}
  [L.Additive] (adj : L ⊣ F)

/-- The adjunction bijection at the regular module is S-linear for the
precomposition action. -/
def homFromEquiv (X : C) :
    (homFrom (L.obj (regular S)) (rightAction L)).obj X ≃ₗ[S] F.obj X where
  __ := (adj.homAddEquiv (regular S) X).trans (evalOne _)
  map_smul' a f := by
    change evalOne _ (adj.homEquiv (regular S) X (L.map (rmul a) ≫ f)) =
      a • evalOne _ (adj.homEquiv (regular S) X f)
    rw [adj.homEquiv_naturality_left, evalOne_rmul]

theorem homFromEquiv_apply (X : C) (f : L.obj (regular S) ⟶ X) :
    homFromEquiv adj X f = adj.homEquiv (regular S) X f (1 : S) := rfl

/-- The Hom presentation with its action of the output ring. -/
def homFromIso : homFrom (L.obj (regular S)) (rightAction L) ≅ F :=
  NatIso.ofComponents (fun X => (homFromEquiv adj X).toModuleIso) (by
    intro X Y g
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun f => ?_
    change adj.homEquiv (regular S) Y (f ≫ g) (1 : S) =
      F.map g (adj.homEquiv (regular S) X f (1 : S))
    rw [adj.homEquiv_naturality_right]
    rfl)

theorem homFromIso_inv (X : C) (x : F.obj X) :
    (homFromIso adj).inv.app X x =
      (adj.homEquiv (regular S) X).symm (ModuleEilenbergWatts.element x) := rfl

/-- Covariant Watts criterion. The source may be any complete well-powered
preadditive category with a zero object and a coseparator. -/
theorem homFrom_iff [HasLimits C] [WellPowered.{u} C] [HasCoseparator C]
    [HasZeroObject C] (G : C ⥤ ModuleCat.{u} S) :
    Continuous G ↔ ∃ (B : C) (ρ : S →+* (End B)ᵐᵒᵖ), Nonempty (G ≅ homFrom B ρ) := by
  constructor
  · intro h
    have := h.additive
    have := (right_iff G).mpr h
    let a := Adjunction.ofIsRightAdjoint G
    have := a.left_adjoint_additive
    exact ⟨_,_,⟨(homFromIso a).symm⟩⟩
  · rintro ⟨B,ρ,⟨e⟩⟩
    rw [continuous_iff]
    have := (continuous_iff _).mp (homFrom_continuous B ρ)
    exact preservesLimits_of_natIso e.symm

/-- Arbitrary rings, left modules on both sides. -/
theorem covariant (G : ModuleCat.{u} R ⥤ ModuleCat.{u} S) :
    Continuous G ↔ ∃ (B : ModuleCat.{u} R) (ρ : S →+* (End B)ᵐᵒᵖ),
      Nonempty (G ≅ homFrom B ρ) := homFrom_iff G

end CatLib.Watts
