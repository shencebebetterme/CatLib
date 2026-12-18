/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:30:06 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MatrixCoefficientCoend

/-! # Computing a matrix coefficient coend at a representing object -/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)
    {P : C} (u : F.obj P)

def atVector [HasCoend (bifunctor F)] : Dual k (F.obj P) →ₗ[k] Coend F where
  toFun φ := coeff F P φ u
  map_add' φ ψ := by simp [coeff,TensorProduct.add_tmul]
  map_smul' r φ := by rw [coeff,coeff,RingHom.id_apply,← map_smul,TensorProduct.smul_tmul']

include u in
theorem atVector_surjective [HasCoend (bifunctor F)]
    (gen : ∀ X, Function.Surjective (fun f : P ⟶ X => (F.map f).hom u)) :
    Function.Surjective (atVector F u) := by
  let S := LinearMap.range (atVector F u)
  have z : S.mkQ = 0 := by
    apply linear_ext F
    intro X φ x
    obtain ⟨f,rfl⟩ := gen X x
    rw [← relation]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  intro x
  exact (show x ∈ S from (Submodule.Quotient.mk_eq_zero S).mp
    (show S.mkQ x = 0 by rw [z]; rfl))

variable [Preadditive C] [Linear k C] [F.Additive] [F.Linear k]
    (h : ∀ X, Function.Bijective (fun f : P ⟶ X => (F.map f).hom u))

def vectorEquiv (X : C) : (P ⟶ X) ≃ₗ[k] F.obj X :=
  LinearEquiv.ofBijective
    { toFun := fun f => (F.map f).hom u
      map_add' := by intros; simp
      map_smul' := by intros; simp } (h X)

/-- Yoneda sends each vector in the representing fiber to an endomorphism. -/
def fromVector (v : F.obj P) : CategoryTheory.End F := End.of
  { app X := ModuleCat.ofHom
      { toFun := fun x => (F.map ((vectorEquiv F u h X).symm x)).hom v
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    naturality X Y f := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨g,rfl⟩ := (vectorEquiv F u h X).surjective x
      have eq : (F.map f).hom (vectorEquiv F u h X g) = vectorEquiv F u h Y (g ≫ f) := by
        change _ = (F.map (g ≫ f)).hom u
        rw [F.map_comp]
        rfl
      simp only [ModuleCat.hom_comp,ModuleCat.hom_ofHom,LinearMap.comp_apply,LinearMap.coe_mk,
        AddHom.coe_mk,eq,LinearEquiv.symm_apply_apply,F.map_comp] }

theorem fromVector_apply (v : F.obj P) : ((fromVector F u h v).asHom.app P).hom u = v := by
  have e : (vectorEquiv F u h P).symm u = 𝟙 P := by
    apply (vectorEquiv F u h P).injective
    rw [LinearEquiv.apply_symm_apply]
    change u = (F.map (𝟙 P)).hom u
    simp
  change (F.map ((vectorEquiv F u h P).symm u)).hom v = v
  rw [e,F.map_id]
  rfl

/-- The coend is the dual of the representing fiber. -/
def represented [HasCoend (bifunctor F)] : Dual k (F.obj P) ≃ₗ[k] Coend F :=
  LinearEquiv.ofBijective (atVector F u) ⟨by
    intro φ ψ e
    apply LinearMap.ext
    intro v
    have t := congrArg (evaluate F (fromVector F u h v)) e
    change evaluate F _ (coeff F P φ u) = evaluate F _ (coeff F P ψ u) at t
    rwa [evaluate_coeff,evaluate_coeff,fromVector_apply] at t,
    atVector_surjective F u (fun X => (h X).surjective)⟩

end CatLib.MatrixCoefficient
