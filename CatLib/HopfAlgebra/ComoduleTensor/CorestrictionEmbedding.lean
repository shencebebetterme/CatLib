/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:29:40 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Corestriction
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.CategoryTheory.EssentialImage

/-! # Embedding comodules along a subcoalgebra

Corestriction along an injective map of coalgebras is fully faithful
and exact. A finite comodule descends whenever its coaction takes values
in the tensor product with the smaller coalgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits TensorProduct
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A B : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B] (f : A →ₗc[k] B)

namespace RightCoaction
variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem IsColinear.of_corestrict (hf : Function.Injective f)
    {ρ : RightCoaction k A V} {σ : RightCoaction k A W} {g : V →ₗ[k] W}
    (h : IsColinear (ρ.corestrict f) (σ.corestrict f) g) : IsColinear ρ σ g := by
  intro v
  apply Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  exact h v

/-- The coaction laws can be checked after an injective change of coefficients. -/
theorem exists_of_mem_range (hf : Function.Injective f) (ρ : RightCoaction k B V)
    (h : ∀ v, ρ.coact v ∈ LinearMap.range (f.toLinearMap.lTensor V)) :
    ∃ σ : RightCoaction k A V, σ.corestrict f = ρ := by
  let e := LinearEquiv.ofInjective (f.toLinearMap.lTensor V)
    (Module.Flat.lTensor_preserves_injective_linearMap _ hf)
  let t := e.symm.toLinearMap ∘ₗ ρ.coact.codRestrict _ h
  have ht : f.toLinearMap.lTensor V ∘ₗ t = ρ.coact := by
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (e.apply_symm_apply (ρ.coact.codRestrict _ h x))
  have co : TensorProduct.assoc k V A A ∘ₗ t.rTensor A ∘ₗ t =
      (Coalgebra.comul (R := k)).lTensor V ∘ₗ t := by
    apply LinearMap.ext
    intro x
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := V) _
      (TensorProduct.map_injective_of_flat_flat f.toLinearMap f.toLinearMap hf hf)
    have hp := LinearMap.congr_fun ρ.coassoc x
    rw [← ht] at hp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor, LinearMap.rTensor,
      TensorProduct.map_map_assoc, TensorProduct.map_map, LinearMap.comp_id,
      LinearMap.id_comp, f.map_comp_comul] at hp ⊢
    exact hp
  have cu : (Coalgebra.counit (R := k)).lTensor V ∘ₗ t = (TensorProduct.mk k V k).flip 1 := by
    have hp := ρ.counit
    rw [← ht, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, f.counit_comp] at hp
    exact hp
  exact ⟨⟨t,co,cu⟩, by cases ρ; simp only [corestrict, ht]⟩

end RightCoaction

namespace FiniteRightComodule
open RightCoaction

instance corestrict_faithful : (corestrict f).Faithful where
  map_injective {X _} _ _ e :=
    hom_ext fun x => congrArg (fun p => linear p ((corestrictEquiv f X).symm x)) e

theorem corestrict_full (hf : Function.Injective f) : (corestrict f).Full where
  map_surjective {X Y} g := by
    let a := (corestrictEquiv f Y).toLinearMap ∘ₗ
      linear g ∘ₗ (corestrictEquiv f X).symm.toLinearMap
    have hg : IsColinear _ _ (linear g) := map_coact g
    have ha : IsColinear X.coaction Y.coaction a :=
      IsColinear.of_corestrict f hf ((corestrictEquiv_colinear f Y).comp
        (hg.comp (corestrictEquiv_colinear f X).symm))
    exact ⟨homMk a ha, hom_ext fun _ => rfl⟩

instance corestrict_preservesFiniteLimits : PreservesFiniteLimits (corestrict f) := by
  have : PreservesFiniteLimits (corestrict f ⋙ forget k B) :=
    preservesFiniteLimits_of_natIso (corestrictForgetIso f)
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget k B)

instance corestrict_preservesFiniteColimits : PreservesFiniteColimits (corestrict f) := by
  have : PreservesFiniteColimits (corestrict f ⋙ forget k B) :=
    preservesFiniteColimits_of_natIso (corestrictForgetIso f)
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forget k B)

/-- A comodule whose coaction factors through the subcoalgebra descends. -/
theorem corestrict_essImage (hf : Function.Injective f) (X : FiniteRightComodule k B)
    (h : ∀ x, X.coaction.coact x ∈ LinearMap.range (f.toLinearMap.lTensor X.obj)) :
    (corestrict f).essImage X := by
  obtain ⟨ρ,hρ⟩ := exists_of_mem_range f hf X.coaction h
  refine ⟨ρ.toFiniteRightComodule, ⟨isoMk
    ((corestrictEquiv f ρ.toFiniteRightComodule).trans ρ.underlyingEquiv) ?_⟩⟩
  have h₁ := (corestrictEquiv_colinear f ρ.toFiniteRightComodule).trans
    ((underlying_colinear ρ).corestrict f)
  rw [hρ] at h₁
  exact h₁

end FiniteRightComodule
end CatLib
