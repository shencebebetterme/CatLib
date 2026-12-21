/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:56:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.Dimension.Normalization
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint

/-! # Transitivity with independent morphism universes -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]

omit [FiniteAbelianCategory k M] in
include k in
/-- A projective object surjecting onto every simple is a separator. -/
theorem separator_of_simple_quotients [LocallyFinite k M] (P : M) [Projective P]
    (h : ∀ j : SimpleClass M, ∃ q : P ⟶ j.rep, Epi q) : IsSeparator P := by
  apply (Preadditive.isSeparator_iff P).mpr
  intro X Y f vanish
  by_contra nz
  have nzI : ¬ IsZero (Abelian.image f) := fun z => nz (by
    rw [← Abelian.image.fac f, z.eq_zero_of_src (Abelian.image.ι f), comp_zero])
  obtain ⟨S,s,i,mono⟩ := (LocallyFinite.finite_length (k := k) _).exists_simple_mono nzI
  obtain ⟨p,ep⟩ := h (SimpleClass.of S)
  let q := p ≫ (SimpleClass.repOfIso S).hom
  have epi : Epi q := inferInstanceAs (Epi (p ≫ (SimpleClass.repOfIso S).hom))
  let a := Projective.factorThru (q ≫ i) (Abelian.factorThruImage f)
  have e := vanish a
  rw [← Abelian.image.fac f, ← Category.assoc, show a ≫ Abelian.factorThruImage f = q ≫ i from
    Projective.factorThru_comp _ _, Category.assoc] at e
  have z : i ≫ Abelian.image.ι f = 0 := (cancel_epi q).1 (by simpa using e)
  have zi : i = 0 := (cancel_mono (Abelian.image.ι f)).1 (by simpa using z)
  exact id_nonzero S ((cancel_mono i).1 (by simp [zi]))

include k in
/-- In a single orbit, finitely many translates suffice to hit all
simples. A projective cover of their sum acts by a separator. -/
theorem translate_separator (ex : IsExactModuleAction C M)
    (reach : ∀ i j : SimpleClass M, ActionReachable C i j)
    {m : M} (hm : ¬ IsZero m) :
    ∃ P : C, Projective P ∧ IsSeparator (P ⊙ₗ m) := by
  obtain ⟨i,q,eq⟩ := (LocallyFinite.finite_length (k := k) m).exists_epi_simple hm
  choose V f hf using fun j => (reach i j).exists_translate_epi k ex
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M)
  let := Fintype.ofFinite (SimpleClass M)
  let P := Projective.over (⨁ V)
  let : Projective (P ⊙ₗ m) := ex P inferInstance m
  refine ⟨P,inferInstance,separator_of_simple_quotients k _ ?_⟩
  intro j
  let := (actionLeft_exact (M := M) (V j)).2
  let p := Projective.π (⨁ V) ≫ biproduct.π V j
  exact ⟨(actionRight C m).map p ≫ (actionLeft M (V j)).map q ≫ f j,inferInstance⟩

include k in
/-- Transitivity without requiring the Hom spaces of the acting and
module categories to be in the same universe. -/
theorem transitive_of_reachable (ex : IsExactModuleAction C M)
    (reach : ∀ i j : SimpleClass M, ActionReachable C i j) : TransitiveAction C M := by
  intro m hm n
  obtain ⟨P,_,sep⟩ := translate_separator k ex reach hm
  let r := Module.finrank k (P ⊙ₗ m ⟶ n)
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let u := (actionRight C m).mapBiproduct (fun _ : Fin r => P)
  let f := biproduct.desc (Module.finBasis k (P ⊙ₗ m ⟶ n))
  have ef : Epi f := FiniteRightAdjoint.epi_basisDesc k _ n sep
  exact ⟨_,_,𝟙 _,u.hom ≫ f,inferInstance,epi_comp u.hom f⟩

section
variable {B X Y : Type*} [Category* B] [MonoidalCategory B]
    [Category* X] [Category* Y] [Abelian X] [Abelian Y]
    [MonoidalLeftAction B X] [MonoidalLeftAction B Y]
    (E : ModuleEquivalence B X Y)

include E in
/-- Equivariant equivalences preserve transitivity across universes. -/
theorem TransitiveAction.transport (t : TransitiveAction B X) : TransitiveAction B Y := by
  let F := E.toFunctor
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  intro x hx y
  let u := F.objObjPreimageIso x
  let v := F.objObjPreimageIso y
  have hn : ¬ IsZero (F.objPreimage x) := fun z => hx ((F.map_isZero z).of_iso u.symm)
  obtain ⟨Z,m,i,p,mi,ep⟩ := t _ hn (F.objPreimage y)
  exact ⟨Z,_,F.map i ≫ (Functor.LeftLinear.μₗIso E.toFunctor Z _).inv ≫
    (actionLeft Y Z).map u.hom,F.map p ≫ v.hom,inferInstance,inferInstance⟩

end

end CatLib
