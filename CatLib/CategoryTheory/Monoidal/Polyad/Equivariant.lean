/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:43:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Group

/-! # Modules over group actions are equivariant objects -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad.ActionType
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C]
    {T : Polyad (fun _ : SingleObj G => C)} (t : T.ActionType)
local notation "⋆" => SingleObj.star G

abbrev structureMap (M : T.Module) (g : G) : (arrow T g).obj (M.obj ⋆) ⟶ M.obj ⋆ :=
  M.act (i := ⋆) (j := ⋆) g

include t in
theorem pair_iso (M : T.Module) (g : G) :
    IsIso ((arrow T g).map (structureMap M g⁻¹) ≫ structureMap M g) := by
  have e : (arrow T g).map (structureMap M g⁻¹) ≫ structureMap M g =
      (cmp T g g⁻¹ (mul_inv_cancel g)).app (M.obj ⋆) ≫ structureMap M 1 :=
    M.mul (i := ⋆) (j := ⋆) (k := ⋆) g g⁻¹ (c := 1) (mul_inv_cancel g)
  rw [e]
  refine IsIso.comp_isIso' (t.2 g g⁻¹ (mul_inv_cancel g) _) ?_
  let := t.1 ⋆ (M.obj ⋆)
  rw [← isIso_comp_left_iff ((T.unit ⋆).app (M.obj ⋆)) _]
  exact (M.unit ⋆).symm ▸ (inferInstanceAs (IsIso (𝟙 (M.obj ⋆))))

include t in
theorem map_iso (M : T.Module) (g : G) : IsIso (structureMap M g) := by
  let f := (arrow T g).map (structureMap M g⁻¹)
  let d := structureMap M g
  have c : IsIso (f ≫ d) := t.pair_iso M g
  have e : Epi f := by
    let := t.pair_iso M g⁻¹
    have h := (arrow T g).map_isIso
      ((arrow T g⁻¹).map (structureMap M g⁻¹⁻¹) ≫ structureMap M g⁻¹)
    rw [Functor.map_comp] at h
    exact epi_of_epi ((arrow T g).map ((arrow T g⁻¹).map (structureMap M g⁻¹⁻¹))) f
  refine ⟨inv (f ≫ d) ≫ f, (cancel_epi f).mp ?_,?_⟩
  · change f ≫ d ≫ inv (f ≫ d) ≫ f = f ≫ 𝟙 _
    rw [← Category.assoc,IsIso.hom_inv_id_assoc,Category.comp_id]
  · exact (Category.assoc _ _ _).trans (IsIso.inv_hom_id _)

abbrev equivariant := letI := t.action; EquivariantObject G C

def toEquivariant : T.Module ⥤ t.equivariant :=
  letI := t.action
  { obj := fun M => {
      obj := M.obj ⋆
      u := fun g => @asIso _ _ _ _ (structureMap M g) (t.map_iso M g)
      mul := fun g h => M.mul (i := ⋆) (j := ⋆) (k := ⋆) g h rfl }
    map := fun f => ⟨f.f ⋆,fun g => (f.comm (i := ⋆) (j := ⋆) g).symm⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

instance : t.toEquivariant.Faithful where
  map_injective e := letI := t.action; Module.Hom.ext (funext fun _ =>
    congrArg EquivariantObject.Hom.hom e)

instance : t.toEquivariant.Full where
  map_surjective f := letI := t.action; ⟨⟨fun _ => f.hom,fun a => (f.comm a).symm⟩,rfl⟩

def ofEquivariant (M : t.equivariant) : T.Module :=
  letI := t.action
  { obj := fun _ => M.obj
    act := fun g => (M.u g).hom
    unit := fun _ => by
      change (T.unit ⋆).app M.obj ≫ (M.u 1).hom = 𝟙 _
      rw [EquivariantObject.u_one]
      exact t.unitIso.inv_hom_id_app M.obj
    mul := fun g h c p => by
      change (g : G) * h = c at p
      subst c
      exact M.mul g h }

instance : t.toEquivariant.EssSurj where
  mem_essImage M := letI := t.action; ⟨t.ofEquivariant M,⟨EquivariantObject.isoMk (Iso.refl M.obj) (by
    intro g
    erw [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
    rfl)⟩⟩

instance : t.toEquivariant.IsEquivalence where

def equivalence : T.Module ≌ t.equivariant := t.toEquivariant.asEquivalence

end CatLib.Polyad.ActionType
