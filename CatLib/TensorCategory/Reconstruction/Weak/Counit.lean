/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:06:56 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.Coalgebra
public import CatLib.HopfAlgebra.Weak.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! # Weak multiplicativity of the reconstructed counit

In (7.85), evaluate the middle coproduct at the unit vector and its
image under h. One leg contracts with the oplax counit. Since the two
unitors agree at the unit, the surviving vector is precisely g(h(1)).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd.Weak
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct MonoidalCategory.ExternalProduct

set_option backward.isDefEq.respectTransparency false
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.LaxMonoidal] [F.OplaxMonoidal]

local notation "I" => 𝟙_ C
local notation "A" => End F

private theorem mixed_right (g : A) :
    (λ_ (F.obj I)).inv ≫ ε F ▷ F.obj I ≫ μ F I I ≫ g.asHom.app (I ⊗ I) ≫
        δ F I I ≫ F.obj I ◁ η F ≫ (ρ_ (F.obj I)).hom = g.asHom.app I := by
  rw [Functor.LaxMonoidal.left_unitality_inv_assoc, g.asHom.naturality_assoc,
    Functor.OplaxMonoidal.right_unitality_hom, unitors_inv_equal, ← F.map_comp,
    Iso.inv_hom_id, F.map_id, Category.comp_id]

private theorem mixed_left (g : A) :
    (ρ_ (F.obj I)).inv ≫ F.obj I ◁ ε F ≫ μ F I I ≫ g.asHom.app (I ⊗ I) ≫
        δ F I I ≫ η F ▷ F.obj I ≫ (λ_ (F.obj I)).hom = g.asHom.app I := by
  rw [Functor.LaxMonoidal.right_unitality_inv_assoc, g.asHom.naturality_assoc,
    Functor.OplaxMonoidal.left_unitality_hom, unitors_equal, ← F.map_comp,
    Iso.inv_hom_id, F.map_id, Category.comp_id]

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

attribute [local instance] coalgebra

/-- The first counit identity of (7.85). -/
theorem counit_mul (f g h : A) :
    counit k F (f*g*h) = WeakBialgebra.counitPair k A f h (comul k F g) := by
  let u := (ε F).hom (1 : k)
  let y := (h.asHom.app I).hom u
  let φ := (η F).hom.comp (f.asHom.app I).hom
  have eval (t : A ⊗[k] A) :
      WeakBialgebra.counitPair k A f h t =
        φ ((F.obj I ◁ η F ≫ (ρ_ (F.obj I)).hom).hom
          (TensorProduct.map (endEvaluation F I u) (endEvaluation F I y) t)) := by
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [WeakBialgebra.counitPair_tmul, TensorProduct.map_tmul]
      change counit k F (f*a) * counit k F (b*h) =
        φ (counit k F (b*h) • (a.asHom.app I).hom u)
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
  rw [eval, comul_apply]
  exact congrArg (fun m => φ (ModuleCat.Hom.hom m y)) (mixed_right k F g).symm

/-- The second counit identity of (7.85), with the legs interchanged. -/
theorem counit_mul_flip (f g h : A) :
    counit k F (f*g*h) = WeakBialgebra.counitPair k A f h
      (TensorProduct.comm k A A (comul k F g)) := by
  let u := (ε F).hom (1 : k)
  let y := (h.asHom.app I).hom u
  let φ := (η F).hom.comp (f.asHom.app I).hom
  have eval (t : A ⊗[k] A) :
      WeakBialgebra.counitPair k A f h (TensorProduct.comm k A A t) =
        φ ((η F ▷ F.obj I ≫ (λ_ (F.obj I)).hom).hom
          (TensorProduct.map (endEvaluation F I y) (endEvaluation F I u) t)) := by
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [TensorProduct.comm_tmul, WeakBialgebra.counitPair_tmul, TensorProduct.map_tmul]
      change counit k F (f*b) * counit k F (a*h) =
        φ (counit k F (a*h) • (b.asHom.app I).hom u)
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
  rw [eval, comul_apply]
  exact congrArg (fun m => φ (ModuleCat.Hom.hom m y)) (mixed_left k F g).symm

end CatLib.FiberEnd.Weak
