/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Matching the fusion data of two multifusion categories whose Grothendieck rings are isomorphic
by an isomorphism that carries the classes of simple objects onto the classes of simple objects.
-/
public import CatLib.TensorCategory.Grothendieck.BasedRing.Properties
public import CatLib.TensorCategory.FusionSubcategory.Properties

@[expose] public section
open CatLib
/-!
# Fusion data from the Grothendieck ring

Let `C` and `D` be semisimple multitensor categories over an algebraically closed field `k`.
A ring isomorphism between their Grothendieck rings that carries the set of classes of simple
objects of `C` onto that of `D` induces a bijection `σ` between the isomorphism classes of simple
objects, and this bijection preserves the fusion multiplicities `dim Hom(c, a ⊗ b)` and the
multiplicities `dim Hom(a, 𝟙)` of the simple objects in the unit object.

* `CatLib.GrothendieckRing.exists_simpleClass_equiv_of_ringEquiv`: the bijection of simple
  classes induced by a ring isomorphism, with the fusion data preserved.
* `CatLib.GrothendieckRing.exists_simpleClass_equiv_of_basis`: the same for two categories
  whose Grothendieck rings are identified with one ring with a basis.

The coordinates of the class of an object in the basis of the simple classes are the dimensions
`dim Hom(a, X)`, by `CatLib.GrothendieckRing.repr_mk_eq_finrank_hom`.
-/

namespace CatLib.GrothendieckRing

open CategoryTheory MonoidalCategory Module

universe w v₁ u₁ v₂ u₂

section Equiv

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [AdmitsMultitensor k C] [HasSimpleBiproducts C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [AdmitsMultitensor k D] [HasSimpleBiproducts D]

/-- **Fusion data from the Grothendieck ring.**  Let `C` and `D` be semisimple multitensor
categories over an algebraically closed field.  A ring isomorphism `ε` between their Grothendieck
rings that carries the classes of simple objects of `C` onto those of `D` induces a bijection `σ`
between the isomorphism classes of simple objects with `ε [a] = [σ a]`.  It preserves the fusion
multiplicities and the multiplicities of the simple objects in the unit object. -/
theorem exists_simpleClass_equiv_of_ringEquiv (ε : GrothendieckRing C ≃+* GrothendieckRing D)
    (hε : ε '' simpleClasses C = simpleClasses D) :
    ∃ σ : SimpleClass C ≃ SimpleClass D,
      (∀ a, ε (of a.rep) = of (σ a).rep) ∧
      (∀ a b c, fusionMultiplicity k (σ a).rep (σ b).rep (σ c).rep = fusionMultiplicity k a.rep b.rep c.rep) ∧
      ∀ a, finrank k ((σ a).rep ⟶ 𝟙_ D) = finrank k (a.rep ⟶ 𝟙_ C) := by
  classical
  obtain ⟨bC, hbC⟩ := exists_basis_simpleClass k (C := C)
  obtain ⟨bD, hbD⟩ := exists_basis_simpleClass k (C := D)
  have hinjC : Function.Injective fun a : SimpleClass C => (of a.rep : GrothendieckRing C) := by
    intro a a' h
    exact bC.injective (by rw [hbC, hbC]; exact h)
  have hinjD : Function.Injective fun a : SimpleClass D => (of a.rep : GrothendieckRing D) := by
    intro a a' h
    exact bD.injective (by rw [hbD, hbD]; exact h)
  have hε' : ε.symm '' simpleClasses D = simpleClasses C := by
    rw [← hε, ← Set.image_comp]
    convert Set.image_id _
    ext x
    simp
  -- the two maps of simple classes
  have h1 : ∀ a : SimpleClass C, ∃ a' : SimpleClass D, ε (of a.rep) = of a'.rep := by
    intro a
    have : ε (of a.rep) ∈ simpleClasses D := by
      rw [← hε]
      exact Set.mem_image_of_mem _ ⟨a.rep, inferInstance, rfl⟩
    rw [simpleClasses_eq_range] at this
    obtain ⟨a', ha'⟩ := this
    exact ⟨a', ha'.symm⟩
  have h2 : ∀ a' : SimpleClass D, ∃ a : SimpleClass C, ε.symm (of a'.rep) = of a.rep := by
    intro a'
    have : ε.symm (of a'.rep) ∈ simpleClasses C := by
      rw [← hε']
      exact Set.mem_image_of_mem _ ⟨a'.rep, inferInstance, rfl⟩
    rw [simpleClasses_eq_range] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha.symm⟩
  choose f hf using h1
  choose g hg using h2
  let σ : SimpleClass C ≃ SimpleClass D :=
    { toFun := f
      invFun := g
      left_inv := fun a => hinjC (by
        change of (g (f a)).rep = of a.rep
        rw [← hg, ← hf, RingEquiv.symm_apply_apply])
      right_inv := fun a' => hinjD (by
        change of (f (g a')).rep = of a'.rep
        rw [← hf, ← hg, RingEquiv.apply_symm_apply]) }
  have hσ : ∀ a, ε (of a.rep) = of (σ a).rep := hf
  -- coordinates are carried to coordinates
  have hrepr : ∀ (x : GrothendieckRing C) (c : SimpleClass C),
      bD.repr (ε x) (σ c) = bC.repr x c := by
    intro x c
    have h : ((Finsupp.lapply (σ c) : (SimpleClass D →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ
        (bD.repr : GrothendieckRing D →ₗ[ℤ] SimpleClass D →₀ ℤ)) ∘ₗ
          (ε : GrothendieckRing C →+ GrothendieckRing D).toIntLinearMap =
        (Finsupp.lapply c : (SimpleClass C →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ
          (bC.repr : GrothendieckRing C →ₗ[ℤ] SimpleClass C →₀ ℤ) := by
      refine bC.ext fun a => ?_
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        AddMonoidHom.coe_toIntLinearMap, Basis.repr_self, Finsupp.lapply_apply]
      change bD.repr (ε (bC a)) (σ c) = _
      rw [hbC, hσ, ← hbD, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hac : a = c
      · rw [ite_eq_left hac, ite_eq_left (congrArg σ hac)]
      · rw [ite_eq_right hac, ite_eq_right fun h => hac (σ.injective h)]
    have h' := congrArg (fun f : GrothendieckRing C →ₗ[ℤ] ℤ => f x) h
    simpa using h'
  refine ⟨σ, hσ, fun a b c => ?_, fun a => ?_⟩
  · have h1 : (fusionMultiplicity k (σ a).rep (σ b).rep (σ c).rep : ℤ) =
        bD.repr (of ((σ a).rep ⊗ (σ b).rep)) (σ c) :=
      (repr_mk_eq_finrank_hom k bD (fun _ => inferInstance) hbD _ _).symm
    have h2 : (fusionMultiplicity k a.rep b.rep c.rep : ℤ) = bC.repr (of (a.rep ⊗ b.rep)) c :=
      (repr_mk_eq_finrank_hom k bC (fun _ => inferInstance) hbC _ _).symm
    have h3 : (of ((σ a).rep ⊗ (σ b).rep) : GrothendieckRing D) = ε (of (a.rep ⊗ b.rep)) := by
      rw [of_tensor, of_tensor, map_mul, hσ, hσ]
    exact_mod_cast h1.trans ((congrArg (fun x => bD.repr x (σ c)) h3).trans
      ((hrepr _ c).trans h2.symm))
  · have h1 : (finrank k ((σ a).rep ⟶ 𝟙_ D) : ℤ) = bD.repr (of (𝟙_ D)) (σ a) :=
      (repr_mk_eq_finrank_hom k bD (fun _ => inferInstance) hbD _ _).symm
    have h2 : (finrank k (a.rep ⟶ 𝟙_ C) : ℤ) = bC.repr (of (𝟙_ C)) a :=
      (repr_mk_eq_finrank_hom k bC (fun _ => inferInstance) hbC _ _).symm
    have h3 : (of (𝟙_ D) : GrothendieckRing D) = ε (of (𝟙_ C)) := by
      rw [of_unit, of_unit, map_one]
    exact_mod_cast h1.trans ((congrArg (fun x => bD.repr x (σ a)) h3).trans
      ((hrepr _ a).trans h2.symm))

/-- **Fusion data from a common based ring.**  Let `C` and `D` be semisimple multitensor
categories over an algebraically closed field whose Grothendieck rings are both isomorphic to a
ring `R` with a basis `b`, the classes of simple objects going onto the basis.  Then there is a
bijection between the isomorphism classes of simple objects of `C` and of `D` that preserves the
fusion multiplicities and the multiplicities of the simple objects in the unit object. -/
theorem exists_simpleClass_equiv_of_basis {ι : Type*} {R : Type*} [Ring R] (b : Basis ι ℤ R)
    (e₁ : GrothendieckRing C ≃+* R) (h₁ : e₁ '' simpleClasses C = Set.range b)
    (e₂ : GrothendieckRing D ≃+* R) (h₂ : e₂ '' simpleClasses D = Set.range b) :
    ∃ σ : SimpleClass C ≃ SimpleClass D,
      (∀ a b c, fusionMultiplicity k (σ a).rep (σ b).rep (σ c).rep = fusionMultiplicity k a.rep b.rep c.rep) ∧
      ∀ a, finrank k ((σ a).rep ⟶ 𝟙_ D) = finrank k (a.rep ⟶ 𝟙_ C) := by
  have hε : (e₁.trans e₂.symm) '' simpleClasses C = simpleClasses D := by
    have : ((e₁.trans e₂.symm : GrothendieckRing C ≃+* GrothendieckRing D) :
        GrothendieckRing C → GrothendieckRing D) = e₂.symm ∘ e₁ := rfl
    rw [this, Set.image_comp, h₁, ← h₂, ← Set.image_comp]
    convert Set.image_id _
    ext x
    simp
  obtain ⟨σ, -, h⟩ := exists_simpleClass_equiv_of_ringEquiv k (e₁.trans e₂.symm) hε
  exact ⟨σ, h⟩

end Equiv

end CatLib.GrothendieckRing
