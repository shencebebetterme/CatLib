/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:07:27 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import CatLib.CategoryTheory.Abelian.ProjectiveHom
public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition

/-! # The dual regular module in an injective and epimorphisms to powers of a simple -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe l v
variable (k : Type l) [Field k] {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]
  [FiniteAbelianCategory k M]

/-- The dual of End(P) embeds equivariantly into Hom(P,I) for an injective I.
Use endomorphism-valued covectors to avoid constraints on the universe of k. -/
theorem dual_separator (P : M) [Projective P] (sep : IsSeparator P) (nz : ¬ IsZero P) :
    ∃ (I : M) (_ : Injective I) (d : Module.Dual k (P ⟶ P) →ₗ[k] (P ⟶ I)),
      Function.Injective d ∧ ∀ u : P ⟶ P, ∀ a, u ≫ d a = d (a.comp (Linear.rightComp k P u)) := by
  let F := (linearCoyoneda k M).obj (op P)
  let : PreservesFiniteColimits F := linearCoyoneda_preservesFiniteColimits_of_projective k P
  let : FiniteDimensional k (F.obj P →ₗ[k] F.obj P) := inferInstanceAs
    (FiniteDimensional k ((P ⟶ P) →ₗ[k] (P ⟶ P)))
  let : FiniteDimensional k (F.obj P ⟶ F.obj P) := Module.Finite.of_surjective
    (ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap (ModuleCat.homLinearEquiv (S := k)).symm.surjective
  obtain ⟨I, ⟨rep⟩⟩ := FiniteRightAdjoint.representable_of_separator k F P sep (F.obj P)
  let E (X : M) : (X ⟶ I) ≃ (F.obj X ⟶ F.obj P) := rep.homEquiv
  have nat {X Y : M} (f : X ⟶ Y) (g : Y ⟶ I) : E X (f ≫ g) = F.map f ≫ E Y g :=
    rep.homEquiv_comp f g
  have inj : Injective I := by
    constructor
    intro X Y g f hf
    have hinj : Function.Injective (F.map f).hom := fun a b h => (cancel_mono f).1 h
    obtain ⟨s, hs⟩ := (F.map f).hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    have split : F.map f ≫ ModuleCat.ofHom s = 𝟙 _ := ModuleCat.hom_ext hs
    refine ⟨(E Y).symm (ModuleCat.ofHom s ≫ E X g), (E X).injective ?_⟩
    rw [nat, Equiv.apply_symm_apply, ← Category.assoc, split, Category.id_comp]
  let e : (P ⟶ I) ≃ₗ[k] (F.obj P ⟶ F.obj P) :=
    { E P with
      map_add' := by
        intro f g
        simpa [Functor.map_add, Preadditive.add_comp, ← nat] using nat (f + g) (𝟙 I)
      map_smul' := by
        intro r f
        simpa [Functor.map_smul, Linear.smul_comp, ← nat] using nat (r • f) (𝟙 I) }
  let c : Module.Dual k (P ⟶ P) →ₗ[k] (F.obj P ⟶ F.obj P) :=
    { toFun := fun a => ModuleCat.ofHom (a.smulRight (𝟙 P))
      map_add' := fun a b => ModuleCat.hom_ext (LinearMap.ext fun x => add_smul _ _ _)
      map_smul' := fun r a => ModuleCat.hom_ext (LinearMap.ext fun x => mul_smul _ _ _) }
  refine ⟨I,inj,e.symm.toLinearMap.comp c,e.symm.injective.comp ?_,?_⟩
  · intro a b eq
    ext x
    exact smul_left_injective k (show 𝟙 P ≠ 0 from mt (IsZero.iff_id_eq_zero _).mpr nz)
      (congrArg (fun f : F.obj P ⟶ F.obj P => f.hom x) eq)
  · intro u a
    apply (E P).injective
    change E P (u ≫ (E P).symm (c a)) = E P ((E P).symm (c _))
    rw [nat,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl

include k in
/-- Independent maps to a simple object give an epimorphism to its power. -/
theorem epi_lift_of_independent [IsAlgClosed k] {ι : Type} [Fintype ι] {X S : M}
    [Simple S] (g : ι → (X ⟶ S)) (ind : LinearIndependent k g) :
    Epi (biproduct.lift g) := by
  let V : ι → M := fun _ => S
  apply epi_of_injective_precomp_simple _ (LocallyFinite.finite_length (k := k) _)
  intro i a b eq
  by_cases h : Nonempty (S ≅ i.rep)
  · obtain ⟨e⟩ := h
    let f : (⨁ V) ⟶ S := (a - b) ≫ e.inv
    have z : biproduct.lift g ≫ f = 0 := by
      unfold f
      rw [← Category.assoc,Preadditive.comp_sub,sub_eq_zero.mpr eq,zero_comp]
    choose c hc using fun j => endomorphism_simple_eq_smul_id k (biproduct.ι V j ≫ f)
    have sum : ∑ j, c j • g j = 0 := by
      rw [← Category.comp_id (biproduct.lift g), ← biproduct.total (f := V),
        Preadditive.comp_sum,Preadditive.sum_comp] at z
      have hh (j : ι) : (biproduct.lift g ≫ biproduct.π V j ≫ biproduct.ι V j) ≫ f = c j • g j := by
        rw [Category.assoc, Category.assoc, ← hc, ← Category.assoc, biproduct.lift_π,
          Linear.comp_smul,Category.comp_id]
      exact (Finset.sum_congr rfl (fun j _ => (hh j).symm)).trans z
    apply (cancel_mono e.inv).mp
    apply biproduct.hom_ext'
    intro j
    have hz := (hc j).symm
    rw [Fintype.linearIndependent_iff.mp ind c sum j,zero_smul] at hz
    unfold f at hz
    rw [Preadditive.sub_comp,Preadditive.comp_sub,sub_eq_zero] at hz
    exact hz
  · apply biproduct.hom_ext'
    intro j
    have zero (f : S ⟶ i.rep) : f = 0 := by
      by_contra ne
      let := isIso_of_hom_simple ne
      exact h ⟨asIso f⟩
    exact (zero _).trans (zero _).symm

end CatLib
