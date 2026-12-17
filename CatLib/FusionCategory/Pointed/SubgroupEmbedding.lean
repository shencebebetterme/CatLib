/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:05:35 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.StabilizerMultiplier
public import CatLib.FusionCategory.ModuleComponent
public import CatLib.Models.GradedVec.TwistedFusion
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # Subgroup models for individual components

Every orbit in a finite semisimple Vec_G^ω-module category is the image
of a fully faithful module functor from a subgroup model.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec.SubgroupAlgebra
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    (ω : G → G → G → kˣ) (h : IsAssociatorCocycle ω)
    {M : Type*} [Category.{u} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction (TwistedGradedVec ω h) M] [LinearModuleCategory (TwistedGradedVec ω h) M k]
local notation "T" => TwistedGradedVec ω h

/-- At each simple s there is a fully faithful Vec_G^ω-linear functor
Mod(k_ψ[H]) → M with essential image the action component of s. -/
theorem exists_subgroupEmbedding (ss : ∀ m : M, IsFiniteSemisimple m) (s : SimpleClass M) :
    ∃ (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
      (F : ModuleFunctor T (RightModules (algebra H (Set.toFinite _) ψ hψ h).X) M),
      F.toFunctor.Full ∧ F.toFunctor.Faithful ∧
        ∀ m, F.toFunctor.essImage m ↔ simpleSupport (simpleActionOrbit T s) m := by
  let S := simpleActionOrbit T s
  let p := simpleSupport S
  let (i : SimpleClass M) : Projective i.rep := projective_of_semisimple ss _
  let := simpleActionOrbit.action (C := T) ss s
  let := simpleActionOrbit.linearModuleCategory (V := T) k ss s
  let := simpleSupport.finiteAbelian S k ss
  let i := Classical.choice (simpleActionOrbit.nonempty_simples (C := T) s)
  let sem := simpleSupport.semisimple S ss
  let irr := simpleActionOrbit.indecomposable (C := T) ss s
  let := simpleAction ω h p.FullSubcategory
  let H := MulAction.stabilizer G i
  obtain ⟨ψ,hψ,⟨E⟩⟩ := exists_twistedSubgroupModuleEquivalence ω h i sem irr
  let incl := fullSubcategoryModuleInclusion p ((simpleActionOrbit.stable (C := T) ss s).action_closed ss)
  let F := E.inverse.toModuleFunctor.comp incl
  have same : F.toFunctor = E.inverse.toFunctor ⋙ p.ι := rfl
  refine ⟨H,ψ,hψ,F,by rw [same]; infer_instance,by rw [same]; infer_instance,?_⟩
  intro m
  constructor
  · rintro ⟨a,⟨e⟩⟩
    exact p.prop_of_iso e (E.inverse.toFunctor.obj a).property
  · intro hm
    let y : p.FullSubcategory := ⟨m,hm⟩
    exact ⟨E.inverse.toFunctor.objPreimage y,⟨p.ι.mapIso (E.inverse.toFunctor.objObjPreimageIso y)⟩⟩

end CatLib.TwistedGradedVec
