/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 04:00:28 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.LinearTransformations
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.FusionCategory.Dimension.Dominant
public import CatLib.LinearAlgebra.SeparatingMultipliers

/-! # Independence of monoidal natural transformations

A scalar matrix coefficient of `α_X` is obtained by pre- and postcomposing
with maps from and to a simple `S`. If `∑ cᵢ • αᵢ = 0`, evaluate at `X ⊗ Y`
and use monoidality to multiply each coefficient by that scalar. This
preserves relations since `S ⊗ -` is faithful. Distinct transformations
are separated by such coefficients.

This is a categorical form of the independence argument for group-like
elements. It also gives a bound on the number of isomorphisms between
two fixed tensor functors, complementary to ENO, *On fusion categories*, §2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal MonoidalPreadditive
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {D : Type*} [Category* D] [FusionCategory k D]

include k in
/-- If `X ≠ 0` then `X ⊗ -` is faithful. Exactness reduces this to
`FPdim(X ⊗ Y) = FPdim(X) * FPdim(Y)`. -/
theorem faithful_tensorLeft_of_nonzero (X : D) (h : ¬ IsZero X) : (tensorLeft X).Faithful := by
  let (Y : D) : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) Y
  obtain ⟨_,_⟩ := exact_of_all_projective (tensorLeft X)
  apply faithful_of_detects_zero
  intro Y z
  by_contra nz
  have e : fusionFPDim k (X ⊗ Y) = 0 := fusionFPDim_of_isZero k z
  rw [fusionFPDim_tensor] at e
  exact (mul_pos (fusionFPDim_pos_of_nonzero k X h) (fusionFPDim_pos_of_nonzero k Y nz)).ne' e

omit [IsAlgClosed k] in
include k in
/-- Simple matrix coefficients separate maps `U ⟶ V` in a fusion category. -/
theorem exists_separating_simple {U V : D} {f g : U ⟶ V} (h : f ≠ g) :
    ∃ (i : SimpleClass D) (u : i.rep ⟶ U) (v : V ⟶ i.rep), u ≫ f ≫ v ≠ u ≫ g ≫ v := by
  by_contra! eq
  apply h
  apply FusionCenter.hom_ext_from_simple k
  intro i u
  by_contra ne
  obtain ⟨v,hv⟩ := (IsMultifusionCategory.semisimple (k := k) V).simple_map_retract
    (sub_ne_zero.mpr ne)
  apply id_nonzero i.rep
  simpa only [Preadditive.sub_comp,Category.assoc,eq,sub_self] using hv.symm

section
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {F G : C ⥤ D} [F.LaxMonoidal] [G.Monoidal] {I : Type*}
    (a : I → (F ⟶ G)) [∀ i, (a i).IsMonoidal]

/-- A linear relation on monoidal transformations remains a relation after
multiplication by any simple matrix coefficient. -/
theorem monoidal_relation_mul {X : C} {S : D} [Simple S]
    (u : S ⟶ F.obj X) (v : G.obj X ⟶ S) (f : I → k)
    (hf : ∀ i, f i • 𝟙 S = u ≫ (a i).app X ≫ v)
    (s : Finset I) (c : I → k) (eq : ∑ i ∈ s, c i • a i = 0) :
    ∑ i ∈ s, (c i * f i) • a i = 0 := by
  let := faithful_tensorLeft_of_nonzero k S (fun z => id_nonzero S (z.eq_of_src _ _))
  ext Y
  have rel : ∑ i ∈ s, c i • ((a i).app X ⊗ₘ (a i).app Y) = 0 := by
    apply (cancel_mono (μ G X Y)).mp
    have e := congrArg (fun t : F ⟶ G => μ F X Y ≫ t.app (X ⊗ Y)) eq
    simpa only [NatTrans.app_sum,NatTrans.app_smul,NatTrans.app_zero,Preadditive.comp_sum,
      Linear.comp_smul,NatTrans.IsMonoidal.tensor,Preadditive.sum_comp,Linear.smul_comp,
      comp_zero,zero_comp] using e
  have component (i : I) :
      u ▷ F.obj Y ≫ ((a i).app X ⊗ₘ (a i).app Y) ≫ v ▷ G.obj Y =
        f i • (S ◁ (a i).app Y) := by
    rw [← tensorHom_id,← tensorHom_id v,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      Category.id_comp,Category.comp_id,← hf]
    simp only [tensorHom_def,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,
      id_whiskerRight,Category.id_comp]
  have e := congrArg (fun w => u ▷ F.obj Y ≫ w ≫ v ▷ G.obj Y) rel
  apply (tensorLeft S).map_injective
  simpa only [NatTrans.app_sum,NatTrans.app_smul,NatTrans.app_zero,Functor.map_zero,
    Functor.map_sum,Functor.map_smul,mul_smul,
    Preadditive.sum_comp,Linear.smul_comp,Preadditive.comp_sum,Linear.comp_smul,
    component,zero_comp,comp_zero] using! e

/-- Distinct monoidal transformations are linearly independent. The source
is any monoidal category and only the target functor must be strong. -/
theorem linearIndependent_monoidalTransformations (inj : Function.Injective a) :
    LinearIndependent k a := by
  apply linearIndependent_of_separating_multipliers
  · intro i z
    have e := NatTrans.IsMonoidal.unit (τ := a i)
    rw [z,NatTrans.app_zero,comp_zero] at e
    let := FusionCategory.simpleUnit (C := D) k
    exact id_nonzero (𝟙_ D) (by simpa only [← e,zero_comp] using (IsIso.hom_inv_id (ε G)).symm)
  · intro i j ne
    obtain ⟨X,diff⟩ : ∃ X, (a i).app X ≠ (a j).app X := by
      by_contra! h
      exact ne (inj (NatTrans.ext (funext h)))
    obtain ⟨l,u,v,neq⟩ := exists_separating_simple k diff
    choose f hf using fun t => endomorphism_simple_eq_smul_id k (u ≫ (a t).app X ≫ v)
    exact ⟨f,fun h => neq (by rw [← hf,← hf,h]),monoidal_relation_mul k a u v f hf⟩

end

/-- Any two fixed linear tensor functors between fusion categories admit
only finitely many monoidal natural transformations. -/
theorem finite_monoidalTransformations {C : Type*} [Category* C] [FusionCategory k C]
    (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k] [F.LaxMonoidal]
    [G.Monoidal] : Finite {a : F ⟶ G // a.IsMonoidal} := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Semisimple.finiteDimensional_natTrans k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) F G
  let : ∀ a : {a : F ⟶ G // a.IsMonoidal}, a.val.IsMonoidal := fun a => a.property
  exact (linearIndependent_monoidalTransformations k
    (fun a : {a : F ⟶ G // a.IsMonoidal} => a.val) Subtype.val_injective).finite

/-- The number of distinct monoidal comparisons is at most
`∑ᵢ dim Hom(F(Sᵢ),G(Sᵢ))`, with no pointedness assumption. -/
theorem card_monoidalTransformations_le {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    [F.LaxMonoidal] [G.Monoidal] :
    Nat.card {a : F ⟶ G // a.IsMonoidal} ≤
      ∑ i : SimpleClass C, Module.finrank k (F.obj i.rep ⟶ G.obj i.rep) := by
  let := finite_monoidalTransformations k F G
  let := Fintype.ofFinite {a : F ⟶ G // a.IsMonoidal}
  let : ∀ a : {a : F ⟶ G // a.IsMonoidal}, a.val.IsMonoidal := fun a => a.property
  let e := Semisimple.componentsLinearEquiv k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) F G
  let := e.symm.finiteDimensional
  have li := linearIndependent_monoidalTransformations k
    (fun a : {a : F ⟶ G // a.IsMonoidal} => a.val) Subtype.val_injective
  rw [Nat.card_eq_fintype_card,← Module.finrank_pi_fintype,← e.finrank_eq]
  exact li.fintype_card_le_finrank

end CatLib
