/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:06:06 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.ExteriorCoefficients

/-! # The coend of an exterior tensor product

A balanced map in two variables descends through each coend in turn. This
identifies the coend of the product functor with the tensor product of
the two coends, for arbitrary finite-dimensional fibers.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Opposite Module TensorProduct
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C D : Type*} [Category* C] [Category* D]
  (F : C ⥤ ModuleCat.{u} k) (G : D ⥤ ModuleCat.{u} k)
  [∀ X, FiniteDimensional k (F.obj X)] [∀ Y, FiniteDimensional k (G.obj Y)]
  (s : Cowedge (bifunctor (exterior F G)))

/-- Test a cowedge on separate matrix coefficients. -/
def cowedgeForm : PairForm F G s.pt :=
  fun X Y => TensorProduct.curry ((s.π (X,Y)).hom.comp (coefficientShuffle F G X Y).toLinearMap)

theorem cowedgeForm_pure (X : C) (Y : D) (φ x ψ y) :
    cowedgeForm F G s X Y (φ ⊗ₜ[k] x) (ψ ⊗ₜ[k] y) =
      (s.π (X,Y)).hom (dualDistribEquiv k (F.obj X) (G.obj Y) (φ ⊗ₜ[k] ψ) ⊗ₜ[k] (x ⊗ₜ[k] y)) := rfl

theorem cowedgeForm_relation {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') (φ x ψ y) :
    cowedgeForm F G s X Y (((F.map f).hom.dualMap φ) ⊗ₜ[k] x)
        (((G.map g).hom.dualMap ψ) ⊗ₜ[k] y) =
      cowedgeForm F G s X' Y' (φ ⊗ₜ[k] (F.map f).hom x) (ψ ⊗ₜ[k] (G.map g).hom y) := by
  rw [cowedgeForm_pure, cowedgeForm_pure, ← pureDual_map]
  exact (congrArg (fun a => ModuleCat.Hom.hom a
    (dualDistribEquiv k (F.obj X') (G.obj Y') (φ ⊗ₜ[k] ψ) ⊗ₜ[k] (x ⊗ₜ[k] y)))
    (Cowedge.condition s (f ×ₘ g)))

theorem cowedgeForm_left : BalancedLeft F G (cowedgeForm F G s) := by
  intro X X' f Y φ x ψ y
  simpa using cowedgeForm_relation F G s f (𝟙 Y) φ x ψ y

theorem cowedgeForm_right : BalancedRight F G (cowedgeForm F G s) := by
  intro X Y Y' g φ x ψ y
  simpa using cowedgeForm_relation F G s (𝟙 X) g φ x ψ y

variable [HasCoend (bifunctor F)] [HasCoend (bifunctor G)]

/-- Descend a cowedge to the tensor product. -/
def exteriorDesc : Coend F ⊗[k] Coend G →ₗ[k] s.pt :=
  descPair F G (cowedgeForm F G s) (cowedgeForm_left F G s) (cowedgeForm_right F G s)

theorem exteriorDesc_coeff (X : C) (Y : D) (φ x ψ y) :
    exteriorDesc F G s (coeff F X φ x ⊗ₜ[k] coeff G Y ψ y) =
      cowedgeForm F G s X Y (φ ⊗ₜ[k] x) (ψ ⊗ₜ[k] y) :=
  descPair_coeff ..

/-- The product cowedge satisfies the full universal property. -/
def exteriorIsColimit : IsColimit (exteriorCowedge F G) := by
  refine Multicofork.IsColimit.mk _ (fun s => ModuleCat.ofHom (exteriorDesc F G s)) ?_ ?_
  · rintro s ⟨X,Y⟩
    apply ModuleCat.hom_ext
    apply tensorPair_ext (V := F.obj X) (W := G.obj Y) (X := F.obj X) (Y := G.obj Y)
    intro φ ψ x y
    change exteriorDesc F G s ((exteriorι F G (X,Y)).hom _) = _
    rw [exteriorι_pure, exteriorDesc_coeff, cowedgeForm_pure]
    rfl
  · intro s m hm
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply linear_ext F
    intro X φ x
    apply linear_ext G
    intro Y ψ y
    have e := congrArg (fun a => ModuleCat.Hom.hom a
      (dualDistribEquiv k (F.obj X) (G.obj Y) (φ ⊗ₜ[k] ψ) ⊗ₜ[k] (x ⊗ₜ[k] y))) (hm (X,Y))
    change m.hom ((exteriorι F G (X,Y)).hom _) = _ at e
    change m.hom (coeff F X φ x ⊗ₜ[k] coeff G Y ψ y) =
      exteriorDesc F G s (coeff F X φ x ⊗ₜ[k] coeff G Y ψ y)
    rw [exteriorDesc_coeff, cowedgeForm_pure]
    rwa [exteriorι_pure] at e

/-- No separate existence assumption on the product coend is needed. -/
theorem exteriorHasCoend : HasCoend (bifunctor (exterior F G)) :=
  ⟨⟨exteriorCowedge F G, exteriorIsColimit F G⟩⟩

section
variable [HasCoend (bifunctor (exterior F G))]

/-- Fubini for the coefficient coends of finite-dimensional fibers. -/
def exteriorCoendEquiv : Coend (exterior F G) ≃ₗ[k] (Coend F ⊗[k] Coend G) :=
  (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (exteriorIsColimit F G)).toLinearEquiv

theorem exteriorCoendEquiv_coeff (X : C) (Y : D) (φ x ψ y) :
    exteriorCoendEquiv F G (coeff (exterior F G) (X,Y)
      (dualDistribEquiv k (F.obj X) (G.obj Y) (φ ⊗ₜ[k] ψ)) (x ⊗ₜ[k] y)) =
        coeff F X φ x ⊗ₜ[k] coeff G Y ψ y := by
  let i := IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (exteriorIsColimit F G)
  have eq : coend.ι (bifunctor (exterior F G)) (X,Y) ≫ i.hom = exteriorι F G (X,Y) :=
    (colimit.isColimit _).fac (exteriorCowedge F G) (.right (X,Y))
  let z := dualDistribEquiv k (F.obj X) (G.obj Y) (φ ⊗ₜ[k] ψ) ⊗ₜ[k] (x ⊗ₜ[k] y)
  rw [← exteriorι_pure F G X Y φ x ψ y]
  change i.hom.hom ((coend.ι (bifunctor (exterior F G)) (X,Y)).hom z) = (exteriorι F G (X,Y)).hom z
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) z

end
end CatLib.MatrixCoefficient
