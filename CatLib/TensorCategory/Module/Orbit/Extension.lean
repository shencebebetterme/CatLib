/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:42:02 +08:00
-/
module

public import CatLib.TensorCategory.Module.Orbit.Intertwiner
public import CatLib.TensorCategory.Module.RegularModuleFunctors
public import CatLib.CategoryTheory.Linear.RetractExtension

/-! # Testing a module isomorphism at one object -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    {F G : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C]
    {m n l : M}

theorem translated_eq (a : F ⟶ G) (ha : IsModuleNatTrans C a) (X : C) (m : M) :
    translated X (a.app m) = a.app (X ⊙ₗ m) := by
  apply (cancel_epi (μₗ F X m)).mp
  rw [translated_μ,ha]

theorem returns_of_trans (a : F ⟶ G) (ha : IsModuleNatTrans C a) (m : M) :
    Returns C (a.app m) := by
  intro X f
  rw [translated_eq a ha]
  exact a.naturality f

theorem equivariant_of_translates (a : F ⟶ G)
    (dense : ∀ n : M, ∃ X : C, Nonempty (Retract n (X ⊙ₗ m)))
    {t : F.obj m ⟶ G.obj m} (ha : ∀ X : C, a.app (X ⊙ₗ m) = translated X t) :
    IsModuleNatTrans C a := by
  have atX (X Y : C) : μₗ F X (Y ⊙ₗ m) ≫ a.app (X ⊙ₗ Y ⊙ₗ m) =
      X ⊴ₗ a.app (Y ⊙ₗ m) ≫ μₗ G X (Y ⊙ₗ m) := by
    rw [ha,← translated_μ]
    congr 1
    apply (cancel_epi (F.map (αₗ X Y m).hom)).mp
    rw [a.naturality,ha]
    exact (Square.assoc X Y t).symm
  intro X n
  obtain ⟨Y,⟨r⟩⟩ := dense n
  let i := (actionLeft M X).map r.i
  have : Mono (G.map (X ⊴ₗ r.i)) := inferInstanceAs (Mono (G.map i))
  apply (cancel_mono (G.map (X ⊴ₗ r.i))).mp
  rw [Category.assoc,← a.naturality,← Category.assoc,← μₗ_naturality_right,
    Category.assoc,atX,Category.assoc,← μₗ_naturality_right,
    ← actionHomRight_comp_assoc,a.naturality,actionHomRight_comp,Category.assoc]

variable [RightRigidCategory C]

/-- Extension requires no finiteness or linear structure, only generation up to retracts. -/
theorem Returns.extend {t : F.obj m ⟶ G.obj m} (h : Returns C t)
    (dense : ∀ n : M, ∃ X : C, Nonempty (Retract n (X ⊙ₗ m))) :
    ∃! a : F ⟶ G, IsModuleNatTrans C a ∧ a.app m = t := by
  let J := inducedFunctor (fun X : C => X ⊙ₗ m)
  let ff := fullyFaithfulInducedFunctor (fun X : C => X ⊙ₗ m)
  let b : J ⋙ F ⟶ J ⋙ G := {
    app X := translated (@_root_.id C X) t
    naturality _ _ f := h.naturality f.hom }
  let a := RetractExtension.extendNat J ff dense b
  have eq (X : C) : a.app (X ⊙ₗ m) = translated X t :=
    RetractExtension.extendNat_app J ff dense b X
  refine ⟨a,⟨equivariant_of_translates a dense eq,?_⟩,?_⟩
  · apply (cancel_epi (F.map (λₗ[C] m).hom)).mp
    rw [a.naturality,eq]
    exact (Square.unit C t).symm
  · rintro c ⟨hc,e⟩
    apply RetractExtension.hom_ext J dense
    intro X
    change c.app ((@_root_.id C X) ⊙ₗ m) = a.app ((@_root_.id C X) ⊙ₗ m)
    rw [eq,← translated_eq c hc,e]

theorem Returns.iso {t : F.obj m ≅ G.obj m} (h : Returns C t.hom)
    (dense : ∀ n : M, ∃ X : C, Nonempty (Retract n (X ⊙ₗ m))) :
    ∃ a : F ≅ G, IsModuleNatTrans C a.hom ∧ a.hom.app m = t.hom := by
  obtain ⟨a,⟨ha,e⟩,_⟩ := h.extend dense
  let J := inducedFunctor (fun X : C => X ⊙ₗ m)
  let ff := fullyFaithfulInducedFunctor (fun X : C => X ⊙ₗ m)
  let H := RetractExtension.fullyFaithful J ff dense N
  have compIso (X : C) : IsIso (a.app (X ⊙ₗ m)) := by
    rw [← translated_eq a ha,e]
    unfold translated
    have : IsIso (X ⊴ₗ t.hom) := inferInstanceAs (IsIso ((actionLeft N X).map t.hom))
    infer_instance
  let W := (whiskeringLeft _ _ N).obj J
  have : IsIso (W.map a) := by
    have (X : InducedCategory M (fun X : C => X ⊙ₗ m)) :
        IsIso ((W.map a).app X) := compIso X
    exact NatIso.isIso_of_isIso_app _
  have : IsIso a := by
    let := H.full
    let := H.faithful
    exact isIso_of_reflects_iso a W
  exact ⟨asIso a,ha,e⟩

theorem isomorphic_iff_returns (F G : ModuleFunctor C M N)
    (dense : ∀ n : M, ∃ X : C, Nonempty (Retract n (X ⊙ₗ m))) :
    Nonempty (F ≅ G) ↔ ∃ t : F.toFunctor.obj m ≅ G.toFunctor.obj m, Returns C t.hom := by
  constructor
  · rintro ⟨a⟩
    exact ⟨(forget.mapIso a).app m,returns_of_trans a.hom.hom a.hom.comm m⟩
  · rintro ⟨t,ht⟩
    obtain ⟨a,ha,_⟩ := ht.iso dense
    exact ⟨isoMk a ha (IsModuleNatTrans.inv a ha)⟩

end CatLib.ModuleFunctor
