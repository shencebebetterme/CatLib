/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:38:06 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Cokernel
public import CatLib.TensorCategory.Module.FiniteRelativeDeligne
public import CatLib.TensorCategory.Module.RelativeDeligneTransport

/-! # Exterior presentations of objects of a balanced product

Write a finite right module as left modules over an algebra A. The
balanced tensor of the regular A-module with n is free on n, hence these
exterior tensors cover the relative Deligne product. The other module
category need not be finite.
-/

@[expose] public section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] LeftActionModules.rightAction monoidalOppositeLeftAction
  FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v u w z
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] {P : Type (max v z)} [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,max v z} (C := C) (M := M) (N := N) (P := P) k)

/-- One fixed first argument suffices to cover every object by a pure tensor. -/
theorem exists_pure_cover :
    ∃ m : M, ∀ p : P, ∃ (n : N) (q : T.tensor.obj.toFunctor.obj (m,n) ⟶ p), Epi q := by
  obtain ⟨A, F, hF⟩ := exists_finite_leftAlgebraPresentation (C := C) (M := M) k
  let (X : C) : PreservesFiniteColimits (actionLeft N X) := (actionLeft_exact X).2
  let S := (LeftActionModules.relativeDeligne (N := N) (A := A.X) k).ofRightEquivalence F
  let e := T.comparison S
  let m := F.toFunctor.objPreimage (LeftActionModules.regular A.X)
  refine ⟨m, fun p => ?_⟩
  let Y := e.functor.obj p
  let i : e.functor.obj (T.tensor.obj.toFunctor.obj (m,Y.A)) ≅ (leftActionMonad N A.X).free.obj Y.A :=
    ((BalancedBifunctor.forget.mapIso (T.comparisonTensorIso S)).app (m,Y.A)) ≪≫
      (LeftActionModules.exterior A.X).mapIso
        ((F.toFunctor.objObjPreimageIso _).prod (Iso.refl Y.A)) ≪≫
      LeftActionModules.regularExteriorIso A.X Y.A
  let q := i.hom ≫ Monad.FreeCoequalizer.π Y
  refine ⟨Y.A, e.functor.preimage q, e.functor.epi_of_epi_map ?_⟩
  rw [CategoryTheory.Functor.map_preimage]
  unfold q
  let : Epi (Monad.FreeCoequalizer.π Y) := MonadAlgebras.epi_map_freePresentation (F := 𝟭 _) Y
  infer_instance

local notation "B" => T.tensor.obj.toFunctor

/-- A presentation by two exterior tensors. The first factor can be
chosen the same in the generators and in the relations. -/
theorem exists_pure_cokernel (p : P) :
    ∃ (m : M) (n₁ n₀ : N) (f : (B).obj (m,n₁) ⟶ (B).obj (m,n₀))
      (π : (B).obj (m,n₀) ⟶ p) (w : f ≫ π = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ π w)) := by
  obtain ⟨m, h⟩ := T.exists_pure_cover
  obtain ⟨n₀, π, hπ⟩ := h p
  obtain ⟨n₁, ρ, hρ⟩ := h (kernel π)
  refine ⟨m, n₁, n₀, ρ ≫ kernel.ι π, π, by rw [Category.assoc, kernel.condition, comp_zero],
    ⟨isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)) ρ rfl⟩⟩

/-- A family right exact in the product variable is also right exact in
the parameter as soon as this holds on pure tensors. -/
theorem exactAt_of_pure {A L : Type*} [Category.{v} A] [Category.{v} L]
    [Abelian A] [Abelian L] [Linear k A] [Linear k L]
    (F : A ⥤ P ⥤ L) (hF : ∀ X, rightExactLinear k P L (F.obj X))
    (G : M → N → A ⥤ L) (hG : ∀ m n, rightExactLinear k A L (G m n))
    (i : ∀ X m n, (F.obj X).obj ((B).obj (m,n)) ≅ (G m n).obj X)
    (nat : ∀ {X Y} (f : X ⟶ Y) m n, (F.map f).app ((B).obj (m,n)) ≫ (i Y m n).hom =
       (i X m n).hom ≫ (G m n).map f) (p : P) :
    rightExactLinear k A L (F ⋙ (evaluation P L).obj p) := by
  obtain ⟨m, n₁, n₀, f, π, w, ⟨hc⟩⟩ := T.exists_pure_cokernel p
  have h (n : N) : IsRightExactLinear k (F.flip.obj ((B).obj (m,n))) := by
    let e : F.flip.obj ((B).obj (m,n)) ≅ G m n :=
      NatIso.ofComponents (fun X => i X m n) (fun f => nat f m n)
    exact ((rightExactLinear_iff k).mp (hG m n)).of_iso e.symm
  exact (rightExactLinear_iff k).mpr
    (TensorCategory.isRightExactLinear_flip_of_cokernel ⟨inferInstance, rfl⟩ ⟨inferInstance, rfl⟩
      F (fun X => (rightExactLinear_iff k).mp (hF X)) f π w hc (h n₁) (h n₀))

end CatLib.RelativeDeligneTensorProduct
