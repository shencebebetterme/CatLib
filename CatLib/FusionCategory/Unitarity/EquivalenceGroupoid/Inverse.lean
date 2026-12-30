/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:13:53 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.EquivalenceGroupoid.Forget
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Unitary.QuasiInverse

/-! # Detecting equivalences of tensor functors -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary.EquivalenceGroupoid
open CategoryTheory
universe v u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {b d : Bool} {k : Arrows}

/-- A monoidal inverse with specified unit and counit inherits the
braiding, if present, from the counit alone. -/
private theorem of_inverse {X Y : Obj.{v,u} b d k} (F : Arrow X Y)
    (G : Y.carrier ⥤ X.carrier) [G.Monoidal]
    (a : 𝟭 X.carrier ≅ F.obj ⋙ G) (c : G ⋙ F.obj ≅ 𝟭 Y.carrier)
    [a.hom.IsMonoidal] [c.hom.IsMonoidal]
    (tri : ∀ x, F.obj.map (a.hom.app x) ≫ c.hom.app (F.obj.obj x) = 𝟙 _)
    (g : ∀ p : d = true, letI := Y.unitary p; letI := X.unitary p; IsUnitary G) :
    ∃ H : Arrow Y X, Nonempty (𝟙 X ≅ F ≫ H) ∧ Nonempty (H ≫ F ≅ 𝟙 Y) := by
  let e : X.carrier ≌ Y.carrier := ⟨F.obj,G,a,c,tri⟩
  let : e.functor.Additive := F.add
  let : e.functor.Linear ℂ := F.linear
  let : e.inverse.Monoidal := inferInstanceAs G.Monoidal
  let H : Arrow Y X := {
    obj := G
    add := CategoryTheory.Equivalence.inverse_additive e
    linear := CategoryTheory.Equivalence.inverseLinear ℂ e
    equiv _ := CategoryTheory.Equivalence.isEquivalence_inverse e
    braided p := by
      let := X.braid p
      let := Y.braid p
      let : e.functor.Braided := F.asBraided p
      have : e.counitIso.hom.IsMonoidal := inferInstanceAs c.hom.IsMonoidal
      let := inverseBraidedOfCounit e
      exact Functor.LaxBraided.braided (F := e.inverse)
    unitary := g }
  exact ⟨H,⟨cellIso a⟩,⟨cellIso c⟩⟩

theorem quasiInverse {X Y : Obj.{v,u} b false k} (F : Arrow X Y) [F.obj.IsEquivalence] :
    ∃ G : Arrow Y X, Nonempty (𝟙 X ≅ F ≫ G) ∧ Nonempty (G ≫ F ≅ 𝟙 Y) := by
  let e := F.obj.asEquivalence
  let : e.functor.Monoidal := F.mon
  let := e.inverseMonoidal
  have : e.unitIso.hom.IsMonoidal := inferInstanceAs e.unit.IsMonoidal
  have : e.counitIso.hom.IsMonoidal := inferInstanceAs e.counit.IsMonoidal
  exact of_inverse F e.inverse e.unitIso e.counitIso e.functor_unitIso_comp (fun h => Bool.noConfusion h)

/-- The dagger quasi-inverse works directly with the specified unitary structures. -/
theorem unitaryQuasiInverse {X Y : Obj.{v,u} b true k} (F : Arrow X Y) [F.obj.IsEquivalence] :
    ∃ G : Arrow Y X, Nonempty (𝟙 X ≅ F ≫ G) ∧ Nonempty (G ≫ F ≅ 𝟙 Y) := by
  let := X.unitary rfl
  let := Y.unitary rfl
  obtain ⟨G,m,a,c,g,_,_,_,_,tri⟩ := (F.unitary rfl).quasiInverse
  exact of_inverse F G a c tri (fun _ => g)

/-- The underlying functor detects equivalences, including at a specified
unitary structure and a specified braiding. -/
theorem exists_equivalence_iff {X Y : Obj.{v,u} b d k} (F : Arrow X Y) :
    (∃ e : Bicategory.Equivalence X Y, e.hom = F) ↔ F.obj.IsEquivalence := by
  constructor
  · rintro ⟨e,rfl⟩
    let p := CategoryTheory.Equivalence.mk e.hom.obj e.inv.obj
      e.unit.hom.iso e.counit.hom.iso
    exact CategoryTheory.Equivalence.isEquivalence_functor p
  · intro t
    have h : ∃ G : Arrow Y X, Nonempty (𝟙 X ≅ F ≫ G) ∧ Nonempty (G ≫ F ≅ 𝟙 Y) := by
      cases d
      · exact quasiInverse F
      · exact unitaryQuasiInverse F
    obtain ⟨_,⟨a⟩,⟨c⟩⟩ := h
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit a c,rfl⟩

/-- The restriction to tensor equivalences is a 2-groupoid. -/
theorem all_equivalences {X Y : Obj.{v,u} b d .equivalences} (F : Arrow X Y) :
    ∃ e : Bicategory.Equivalence X Y, e.hom = F :=
  (exists_equivalence_iff F).mpr (F.equiv rfl)

end CatLib.Unitary.EquivalenceGroupoid
