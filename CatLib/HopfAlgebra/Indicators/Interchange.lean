/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:40:45 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.IntegralPair

/-! # The canonical interchange in the representation category -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.Integrals
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid repFiniteTensor

open Limits
attribute [local instance] Abelian.hasFiniteBiproducts

private theorem on_vectors {C : Type (u+1)} [Category.{u} C] [Abelian C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Additive] {T : C} (ht : IsSumOfTensorUnits T)
    (P : F.obj T → Prop) (sum : ∀ {n : ℕ} (f : Fin n → F.obj T),
      (∀ i, P (f i)) → P (∑ i, f i))
    (vec : ∀ (p : 𝟙_ C ⟶ T) (x : F.obj (𝟙_ C)), P ((F.map p).hom x))
    (x : F.obj T) : P x := by
  obtain ⟨n,⟨e⟩⟩ := ht
  let W := fun _ : Fin n => 𝟙_ C
  let p i := biproduct.ι W i ≫ e.inv
  let q i := e.hom ≫ biproduct.π W i
  have h : ∑ i, q i ≫ p i = 𝟙 T := by
    simp only [p, q, Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc _ _ e.inv, ← Preadditive.sum_comp,
      biproduct.total]
    erw [Category.comp_id, Iso.hom_inv_id]
  have eq := congrArg (fun f => (F.map f).hom x) h
  simp only [F.map_sum, F.map_comp, F.map_id, ModuleCat.hom_sum, LinearMap.sum_apply] at eq
  refine Eq.mp (congrArg P eq) (sum _ fun i => ?_)
  exact vec (p i) ((F.map (q i)).hom x)

theorem swap_apply (T : FiniteModuleRep k H) (ht : IsSumOfTensorUnits T)
    (Y : FiniteModuleRep k H) (y : Y.V) (x : T.V) :
    (swap k ht Y).hom.hom.hom (y ⊗ₜ[k] x) = x ⊗ₜ[k] y := by
  let Z : Center (FiniteModuleRep k H) := ⟨T, (exists_crossing k ht).choose⟩
  let F := Center.forget (FiniteModuleRep k H) ⋙ FiniteModuleRep.forget k H
  have h : (swap k ht Y).inv.hom.hom (x ⊗ₜ[k] y) = y ⊗ₜ[k] x := by
    refine on_vectors k F (T := Z) (exists_crossing k ht).choose_spec
      (fun w => (swap k ht Y).inv.hom.hom (w ⊗ₜ[k] y) = y ⊗ₜ[k] w) ?_ ?_ x
    · intro n f hf
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, hf]
    · intro p r
      have e := congrArg (fun g => (FiniteModuleRep.Hom.hom g).hom
        ((1 : k) ⊗ₜ[k] y)) (p.comm Y)
      change (swap k ht Y).inv.hom.hom (p.f.hom.hom (1 : k) ⊗ₜ[k] y) =
        ((1 : k) • y) ⊗ₜ[k] p.f.hom.hom (1 : k) at e
      rw [one_smul] at e
      change (swap k ht Y).inv.hom.hom (p.f.hom.hom (show k from r) ⊗ₜ[k] y) = _
      have er : p.f.hom.hom r = (show k from r) • p.f.hom.hom (1 : k) :=
        (congrArg p.f.hom.hom (mul_one (show k from r)).symm).trans (map_smul p.f.hom.hom (show k from r) (1 : k))
      change _ = y ⊗ₜ[k] p.f.hom.hom r
      rw [er, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, e, TensorProduct.tmul_smul]
  rw [← h]
  exact congrArg (fun g => (FiniteModuleRep.Hom.hom g).hom (x ⊗ₜ[k] y)) (swap k ht Y).inv_hom_id

variable {I : FiniteModuleRep k H ⥤ Center (FiniteModuleRep k H)}
  (a : Center.forget _ ⊣ I) (D : FiniteModuleRep k H)

variable (d : D.V ≃ₗ[k] k)

theorem transform_apply (t : 𝟙_ _ ⟶ (I.obj D).1) (X : FiniteModuleRep k H) (x : X.V) :
    ((transform k a t).app X).hom.hom x =
      X.ρ (coord k H a D d (t.hom.hom (1 : k))) x ⊗ₜ[k] d.symm 1 := by
  rw [transform_app]
  exact evaluate k H a D d X _ x


variable [IsAlgClosed k] (h : IsTensorInvertible D) (v : Normalization k a D)

theorem interchange_apply (X Y : FiniteModuleRep k H) (x : X.V) (y : Y.V) :
    (interchange k a h v.invariant X Y).hom.hom (y ⊗ₜ[k] x) =
      (X.ρ (element k H a D d v) x ⊗ₜ[k] y) ⊗ₜ[k] d.symm 1 := by
  let L := ((TensorProduct.mk k X.V Y.V).flip y).rTensor D.V
  have e := congrArg L (transform_apply k H a D d v.element X x)
  rw [← projection_inclusion] at e
  refine Eq.trans ?_ e
  let T := integrated k a v.element X
  let i := (inclusion k a v.element X).hom.hom
  let s := swap k (integration_trivial k a v.element v.invariant h X) Y
  let t : T.V ⊗[k] D.V := (projection k a v.element X).hom.hom x
  change (i.rTensor Y.V).rTensor D.V (s.hom.hom.hom.rTensor D.V
    ((TensorProduct.assoc k Y.V T.V D.V).symm (y ⊗ₜ[k] t))) = L (i.rTensor D.V t)
  clear e
  induction t with
  | add t u ht hu => simp only [TensorProduct.tmul_add, map_add, ht, hu]
  | tmul z c =>
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, swap_apply]
    rfl

end CatLib.HopfIndicator
