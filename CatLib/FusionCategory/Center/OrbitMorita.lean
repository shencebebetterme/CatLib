/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:25:14 +08:00
-/
module

public import CatLib.FusionCategory.ModuleComponent
public import CatLib.FusionCategory.Center.CentralTranslationDominance
public import CatLib.TensorCategory.Module.RestrictEndofunctors
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor

/-! # Morita duals on an orbit component

Suppose `B` acts by module endofunctors on `M`, preserving one action orbit.
If every central translation lies in its image, the restricted action on
that component is dominant. At equal global dimensions it realizes Morita
equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits MonoidalOpposite
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [FusionCategory k C] {B : Type*} [Category* B] [FusionCategory k B]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [FiniteAbelianCategory k M] [LinearModuleCategory C M k]
  (ss : ∀ m : M, IsFiniteSemisimple m) (s : SimpleClass M)
  (F : B ⥤ RightExactModuleFunctor C M M k) [F.Monoidal] [F.Additive] [F.Linear k]
local notation "P" => simpleSupport (simpleActionOrbit C s)

include ss s in
/-- An action preserving the component of `s` and containing the central translations
restricts to a dominant comparison `B^rev → Fun_C(M_s,M_s)`. If the global
dimensions agree, the component is a categorical Morita witness. -/
theorem morita_of_orbit_action (hf : ∀ b (m : (P).FullSubcategory), (P) ((F.obj b).obj.toFunctor.obj m.obj))
    (central : ∀ Z : Center C, ∃ b : B, Nonempty ((F.obj b).obj ≅ ModuleFunctor.centralTranslation Z))
    (dim : fusionGlobalFPDim (C := B) k = fusionGlobalFPDim (C := C) k) :
    AreCategoricallyMoritaEquivalent.{w,v} k C B := by
  let p := simpleSupport (simpleActionOrbit C s)
  let N := p.FullSubcategory
  let closed := (simpleActionOrbit.stable (C := C) ss s).action_closed ss
  let (i : SimpleClass M) : Projective i.rep := projective_of_semisimple ss _
  let := simpleActionOrbit.action (C := C) ss s
  let := simpleActionOrbit.linearModuleCategory (V := C) k ss s
  let := simpleSupport.finiteAbelian (simpleActionOrbit C s) k ss
  let := simpleActionOrbit.nonempty_simples (C := C) s
  let sem := simpleSupport.semisimple (simpleActionOrbit C s) ss
  let irr := simpleActionOrbit.indecomposable (C := C) ss s
  let (m : N) : Projective m := projective_of_semisimple sem _
  let H := F ⋙ (rightExactModuleFunctor C M M k).ι
  let G := ModuleFunctor.restrictFamily p closed H hf
  let : G.Monoidal := ModuleFunctor.restrictFamilyMonoidal p closed H hf
  have exactG (b : B) : rightExactModuleFunctor C N N k (G.obj b) := by
    let T := (F.obj b).obj.toFunctor
    let : T.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (F.obj b).property.1
    let : T.Linear k := (F.obj b).property.2
    let : (G.obj b).toFunctor.Additive := {
      map_add := fun {_ _ f g} => p.hom_ext (T.map_add (f := f.hom) (g := g.hom)) }
    exact ⟨(exact_of_all_projective _).2, ⟨fun f r => p.hom_ext (T.map_smul r f.hom)⟩⟩
  let K := (rightExactModuleFunctor C N N k).lift G exactG
  let : K.Monoidal := monoidalLift _ G exactG
  let : K.Additive := by
    constructor
    intro b d f g
    apply ObjectProperty.hom_ext; apply ModuleFunctor.Hom.ext; ext n
    exact congrArg (fun t => t.hom.hom.app n.obj) (F.map_add (f := f) (g := g))
  let : K.Linear k := by
    constructor
    intro b d f r
    apply ObjectProperty.hom_ext; apply ModuleFunctor.Hom.ext; ext n
    exact congrArg (fun t => t.hom.hom.app n.obj) (F.map_smul r f)
  let : (reversedFunctor K).Additive := inferInstanceAs (unmopFunctor B ⋙ K ⋙ mopFunctor _).Additive
  let : (reversedFunctor K).Linear k := inferInstanceAs ((unmopFunctor B ⋙ K ⋙ mopFunctor _).Linear k)
  apply morita_of_dominant_dualFunctor k sem irr (reversedFunctor K) _ dim
  apply DualModuleCategory.dominant_of_centralTranslations k sem irr
  intro Z
  obtain ⟨b, ⟨e⟩⟩ := central Z
  let q := ModuleFunctor.restrictCentralIso p closed (F.obj b).obj (hf b) Z e
  exact ⟨mop b, ⟨(ObjectProperty.isoMk (rightExactModuleFunctor C N N k) q.symm).mop⟩⟩

end CatLib
