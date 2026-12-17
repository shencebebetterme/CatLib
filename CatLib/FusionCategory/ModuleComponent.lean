/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:57:40 +08:00
-/
module

public import CatLib.FusionCategory.ModuleSupport
public import CatLib.CategoryTheory.Semisimple.SupportedObjects
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.TensorCategory.Module.FullSubcategoryAction

/-! # Indecomposable components of a semisimple module category

Two simples `s,t` lie in the same component when some translate `X ⊙ s`
surjects onto `t`. Splitting and rigidity make this an equivalence relation.
The full subcategory on one orbit inherits the action of the tensor category.
See EGNO, *Tensor Categories*, §7.6.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C M : Type*} [Category* C] [Category* M] [MonoidalCategory C] [Abelian M] [MonoidalLeftAction C M]
  (ss : ∀ m : M, IsFiniteSemisimple m)

/-- The orbit of `s` consists of the simple quotients `X ⊙ s ↠ t`. -/
def simpleActionOrbit (C : Type*) [Category* C] [MonoidalCategory C] [MonoidalLeftAction C M]
    (s : SimpleClass M) : Set (SimpleClass M) :=
  {t | ∃ (X : C) (f : X ⊙ₗ s.rep ⟶ t.rep), Epi f}

namespace simpleActionOrbit
theorem refl (s : SimpleClass M) : s ∈ simpleActionOrbit C s := ⟨𝟙_ C, (λₗ[C] s.rep).hom, inferInstance⟩

include ss in
theorem trans {s t u : SimpleClass M} (h : t ∈ simpleActionOrbit C s) (q : u ∈ simpleActionOrbit C t) :
    u ∈ simpleActionOrbit C s := by
  obtain ⟨X,f,hf⟩ := h
  obtain ⟨Y,g,hg⟩ := q
  let := (ss _).isSplitEpi f
  exact ⟨Y ⊗ X, (αₗ Y X s.rep).hom ≫ (actionLeft M Y).map f ≫ g, inferInstance⟩

include ss in
/-- Passing to the mate `Xᘁ ⊙ t → s` of a section `t → X ⊙ s` reverses reachability. -/
theorem symm [RightRigidCategory C] [∀ X : C, (actionLeft M X).Additive] {s t : SimpleClass M}
    (h : t ∈ simpleActionOrbit C s) : s ∈ simpleActionOrbit C t := by
  obtain ⟨X,f,hf⟩ := h
  let := (ss _).isSplitEpi f
  let a := actionDualAdjunction M X (Xᘁ)
  let g := (a.homEquiv t.rep s.rep).symm (section_ f)
  have nz : g ≠ 0 := by
    intro z
    have eq := (a.homEquiv t.rep s.rep).apply_symm_apply (section_ f)
    change a.homEquiv t.rep s.rep g = section_ f at eq
    rw [z, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero] at eq
    exact id_nonzero t.rep ((IsSplitEpi.id f).symm.trans (by rw [← eq, zero_comp]))
  exact ⟨Xᘁ, g, epi_of_nonzero_to_simple nz⟩

include ss in
theorem stable (s : SimpleClass M) : IsStableSimpleSupport (C := C) (simpleActionOrbit C s) := by
  intro t ht X n v he j
  obtain ⟨e⟩ := he
  apply trans ss ht
  exact ⟨X, e.hom ≫ biproduct.π (fun l => (v l).rep) j, inferInstance⟩

end simpleActionOrbit

namespace IsStableSimpleSupport
variable {S : Set (SimpleClass M)} (h : IsStableSimpleSupport (C := C) S) [∀ X : C, (actionLeft M X).Additive]
include ss h in
/-- A stable set `S` of simples defines a full subcategory closed under all translates. -/
theorem action_closed (X : C) (m : M) (hm : simpleSupport S m) : simpleSupport S (X ⊙ₗ m) := by
  rintro i ⟨f,nz⟩
  obtain ⟨n,v,⟨e⟩⟩ := (ss m).exists_rep_decomposition
  let F := actionLeft M X
  let p := F.mapIso e ≪≫ F.mapBiproduct (fun j => (v j).rep)
  by_contra hi
  apply nz
  apply (cancel_mono p.hom).mp
  apply biproduct.hom_ext
  intro j
  rw [zero_comp, zero_comp]
  by_contra ne
  exact hi (h.of_nonzero ss (simpleSupport.mem_of_decomposition S hm v e j) X ((f ≫ p.hom) ≫ biproduct.π _ j) ne)

end IsStableSimpleSupport

namespace simpleActionOrbit
variable (s : SimpleClass M)
local notation "P" => simpleSupport (simpleActionOrbit C s)

/-- The objects supported on an orbit are the objects of the corresponding module component. -/
abbrev Component := (P).FullSubcategory

variable [∀ X : C, (actionLeft M X).Additive]

/-- The component inherits `X ⊙ m` and the ambient associator and unit constraints. -/
@[instance_reducible] def action : MonoidalLeftAction C (Component (C := C) s) :=
  fullSubcategoryAction (P) ((stable (C := C) ss s).action_closed ss)

variable [∀ i : SimpleClass M, Projective i.rep]

omit [∀ X : C, (actionLeft M X).Additive] [∀ i : SimpleClass M, Projective i.rep] in
/-- Each component is nonzero, since it contains its generating simple `s`. -/
theorem nonempty_simples : Nonempty (SimpleClass (Component (C := C) s)) :=
  ⟨(simpleSupport.simpleEquiv (simpleActionOrbit C s)).symm ⟨s, refl s⟩⟩

/-- The orbit component is indecomposable. Each simple in it can be reached
from each other by a quotient of a translate. -/
theorem indecomposable [RightRigidCategory C] :
    let := action (C := C) ss s
    IsIndecomposableSemisimpleAction (C := C) (M := Component (C := C) s) := by
  let := action (C := C) ss s
  apply indecomposable_of_simple_quotients (simpleSupport.semisimple _ ss)
  intro i j
  let := simpleSupport.simple_underlying (simpleActionOrbit C s) i.rep
  let := simpleSupport.simple_underlying (simpleActionOrbit C s) j.rep
  let a := SimpleClass.of i.rep.obj
  let b := SimpleClass.of j.rep.obj
  let ei := SimpleClass.repOfIso i.rep.obj
  let ej := SimpleClass.repOfIso j.rep.obj
  have ha : a ∈ simpleActionOrbit C s := i.rep.property a ⟨ei.hom, (isIso_iff_nonzero _).mp ei.isIso_hom⟩
  have hb : b ∈ simpleActionOrbit C s := j.rep.property b ⟨ej.hom, (isIso_iff_nonzero _).mp ej.isIso_hom⟩
  obtain ⟨X,f,hf⟩ := trans ss (symm ss ha) hb
  let g : X ⊙ₗ i.rep ⟶ j.rep := (P).homMk ((actionLeft M X).map ei.inv ≫ f ≫ ej.hom)
  have epi : Epi ((P).ι.map g) := inferInstanceAs (Epi ((actionLeft M X).map ei.inv ≫ f ≫ ej.hom))
  exact ⟨X, g, (P).ι.epi_of_epi_map epi⟩

end simpleActionOrbit

namespace simpleActionOrbit
section Linear
variable (k : Type*) [Field k] {V N : Type*} [Category* V] [FusionCategory k V]
  [Category* N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
  [MonoidalLeftAction V N] [LinearModuleCategory V N k]
  (hs : ∀ n : N, IsFiniteSemisimple n) (i : SimpleClass N)
local notation "Q" => simpleSupport (simpleActionOrbit V i)

/-- The orbit component inherits the linear module structure, with action
`(X,m) ↦ X ⊙ m` and the ambient scalar multiplication on morphisms. -/
theorem linearModuleCategory :
    let (j : SimpleClass N) : Projective j.rep := projective_of_semisimple hs _
    let := action (C := V) hs i
    LinearModuleCategory V (Component (C := V) i) k := by
  let (j : SimpleClass N) : Projective j.rep := projective_of_semisimple hs _
  let := action (C := V) hs i
  let := simpleSupport.finiteAbelian (simpleActionOrbit V i) k hs
  let (X : V) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let (m : Component (C := V) i) : (actionRight V m.obj).Additive :=
    Functor.additive_of_preserves_binary_products _
  let (m : Component (C := V) i) : (actionRight V m).Additive :=
    { map_add := fun {_ _} f g => (Q).hom_ext ((actionRight V m.obj).map_add (f := f) (g := g)) }
  exact {
    additive_left X := { map_add := fun {_ _} f g => (Q).hom_ext ((actionLeft N X).map_add (f := f.hom) (g := g.hom)) }
    linear_left X := { map_smul := fun {_ _} f r => (Q).hom_ext ((actionLeft N X).map_smul r f.hom) }
    linear_right m := { map_smul := fun {_ _} f r => (Q).hom_ext ((actionRight V m.obj).map_smul r f) }
    leftExact_right m := (exact_of_all_projective _).1
    rightExact_right m := (exact_of_all_projective _).2 }

end Linear
end simpleActionOrbit
end CatLib
