/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:31:17 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal
public import CatLib.TensorCategory.Reconstruction.FiberEquivalence
public import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# Restriction of finite-dimensional representations

Restriction along an algebra map leaves vector spaces and intertwiners
unchanged. For a bialgebra map the identity maps on the tensor product and
on the ground field are intertwiners, by compatibility with Δ and ε.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v w
variable (k : Type u) [Field k] {A : Type v} {B : Type w} [Ring A] [Ring B]

section Algebra
variable [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)

/-- Pull back each representation along an algebra homomorphism. -/
def restrict : FiniteModuleRep k B ⥤ FiniteModuleRep k A where
  obj X := { V := X.V, ρ := X.ρ.comp f }
  map u := ⟨u.hom, fun a x => u.comm (f a) x⟩

@[simp] theorem restrict_obj_V (X : FiniteModuleRep k B) :
    ((restrict k f).obj X).V = X.V := rfl

@[simp] theorem restrict_obj_ρ (X : FiniteModuleRep k B) (a : A) :
    ((restrict k f).obj X).ρ a = X.ρ (f a) := rfl

@[simp] theorem restrict_map_hom {X Y : FiniteModuleRep k B} (u : X ⟶ Y) :
    ((restrict k f).map u).hom = u.hom := rfl

instance : (restrict k f).Faithful where
  map_injective h := by
    have h' := congrArg Hom.hom h
    exact hom_ext h'

/-- Restriction along a surjection is full, since intertwining can be tested on lifts. -/
theorem restrict_full (hf : Function.Surjective f) : (restrict k f).Full where
  map_surjective {X Y} a := by
    refine ⟨⟨a.hom,?_⟩,hom_ext rfl⟩
    intro b x
    obtain ⟨z,rfl⟩ := hf b
    exact a.comm z x

instance : (restrict k f).Additive where
  map_add := by intros; rfl

instance : (restrict k f).Linear k where
  map_smul := by intros; rfl

/-- Restriction along an algebra isomorphism is an equivalence with inverse
given by restriction along its inverse. -/
def restrictEquivalence (e : A ≃ₐ[k] B) : FiniteModuleRep k B ≌ FiniteModuleRep k A :=
  CategoryTheory.Equivalence.mk (restrict k e.toAlgHom) (restrict k e.symm.toAlgHom)
    (NatIso.ofComponents (fun X => isoMk (Iso.refl X.V) (fun b x => by
      change X.ρ b x = X.ρ (e (e.symm b)) x
      rw [e.apply_symm_apply])) (fun u => hom_ext rfl))
    (NatIso.ofComponents (fun X => isoMk (Iso.refl X.V) (fun a x => by
      change X.ρ (e.symm (e a)) x = X.ρ a x
      rw [e.symm_apply_apply])) (fun u => hom_ext rfl))

end Algebra

section Bialgebra
variable [Bialgebra k A] [Bialgebra k B] (f : A →ₐc[k] B)

/-- The identity on the ground field respects the two counit actions. -/
def restrictUnitIso : 𝟙_ (FiniteModuleRep k A) ≅ (restrict k f.toAlgHom).obj (𝟙_ _) :=
  isoMk (Iso.refl (𝟙_ (ModuleCat.{u} k))) (fun a r => by
    change Coalgebra.counit (R := k) a * (show k from r) =
      Coalgebra.counit (R := k) (f a) * (show k from r)
    rw [CoalgHomClass.counit_comp_apply])

/-- Restricting the tensor product action is the same as tensoring the two
restricted actions. -/
theorem restrict_tensor_ρ (X Y : FiniteModuleRep k B) (a : A) :
    (tensor ((restrict k f.toAlgHom).obj X) ((restrict k f.toAlgHom).obj Y)).ρ a =
      (tensor X Y).ρ (f a) := by
  refine TensorProduct.ext' fun x y => ?_
  have ht := tensor_ρ_apply_tmul X Y (f a) x y
  rw [← CoalgHomClass.map_comp_comul_apply f a, TensorProduct.map_map] at ht
  exact (tensor_ρ_apply_tmul ((restrict k f.toAlgHom).obj X)
    ((restrict k f.toAlgHom).obj Y) a x y).trans ht.symm

/-- The identity tensor comparison for restriction along a bialgebra map. -/
def restrictTensorIso (X Y : FiniteModuleRep k B) :
    (restrict k f.toAlgHom).obj X ⊗ (restrict k f.toAlgHom).obj Y ≅
      (restrict k f.toAlgHom).obj (X ⊗ Y) :=
  isoMk (Iso.refl (X.V ⊗ Y.V)) (fun a t => LinearMap.congr_fun (restrict_tensor_ρ k f X Y a) t)

/-- Restriction along a bialgebra homomorphism is strong monoidal. -/
@[instance_reducible] def restrictMonoidal : (restrict k f.toAlgHom).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := restrictUnitIso k f
    μIso := restrictTensorIso k f
    μIso_hom_natural_left := fun u X => hom_ext (μ_natural_left (forget k B) u X)
    μIso_hom_natural_right := fun X u => hom_ext (μ_natural_right (forget k B) X u)
    associativity := fun X Y Z =>
      hom_ext (Functor.LaxMonoidal.associativity (forget k B) X Y Z)
    left_unitality := fun X => hom_ext (left_unitality (forget k B) X)
    right_unitality := fun X => hom_ext (right_unitality (forget k B) X) }

/-- Restriction preserves the fiber functor with its monoidal structure. -/
theorem restrict_forget_monoidallyIsomorphic :
    letI := restrictMonoidal k f
    MonoidallyIsomorphic (forget k B) (restrict k f.toAlgHom ⋙ forget k A) := by
  let := restrictMonoidal k f
  refine ⟨Iso.refl (forget k B), ⟨?_, ?_⟩⟩
  · rfl
  · intro X Y
    change 𝟙 _ ≫ 𝟙 _ = (𝟙 X.V ⊗ₘ 𝟙 Y.V) ≫ 𝟙 _ ≫ 𝟙 _
    simp

/-- EGNO 5.2.3. Isomorphic bialgebras give linearly and monoidally equivalent
representation categories over vector spaces, even across universes. -/
theorem restrict_fiberEquivalent (e : A ≃ₐc[k] B) :
    FiberEquivalent k (forget k B) (forget k A) :=
  ⟨restrictEquivalence k e.toAlgEquiv, inferInstanceAs ((restrict k e.toAlgEquiv.toAlgHom).Linear k),
    restrictMonoidal k e.toBialgHom, restrict_forget_monoidallyIsomorphic k e.toBialgHom⟩

end Bialgebra
end CatLib.FiniteModuleRep
