/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:53:16 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Comparing actual braidings by fully faithful tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful]

/-- Restriction of a braiding along a fixed fully faithful monoidal functor. -/
@[instance_reducible] def pullBraiding [F.Monoidal] (d : BraidedCategory D) :
    BraidedCategory C := @BraidedCategory.ofFullyFaithful _ _ _ _ _ _ F _ _ _ d

theorem pullBraiding_map [F.Monoidal] (d : BraidedCategory D) (X Y : C) :
    F.map (@braiding C _ _ (pullBraiding F d) X Y).hom =
      δ F X Y ≫ (@braiding D _ _ d (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  let := d
  simp +instances [pullBraiding,ofFullyFaithful,ofFaithful]

private theorem braiding_eq {b c : BraidedCategory C}
    (h : ∀ X Y, (@braiding C _ _ b X Y).hom = (@braiding C _ _ c X Y).hom) :
    b = c := by
  have e : @braiding C _ _ b = @braiding C _ _ c := funext fun X => funext fun Y => Iso.ext (h X Y)
  cases b
  cases c
  congr

/-- A braided embedding recovers the original braiding of its source. -/
theorem pullBraiding_of_braided [b : BraidedCategory C] [d : BraidedCategory D] [F.Braided] :
    pullBraiding F d = b := by
  apply braiding_eq
  intro X Y
  apply F.map_injective
  exact (pullBraiding_map F d X Y).trans (F.map_braiding X Y).symm

/-- Restriction to the source of a tensor equivalence distinguishes all braidings. -/
theorem pullBraiding_injective [F.Monoidal] [F.EssSurj] : Function.Injective (pullBraiding F) := by
  intro b c e
  have t (X Y : C) :
      (@braiding D _ _ b (F.obj X) (F.obj Y)).hom =
      (@braiding D _ _ c (F.obj X) (F.obj Y)).hom := by
    apply (cancel_epi (δ F X Y)).mp
    apply (cancel_mono (μ F Y X)).mp
    rw [Category.assoc,Category.assoc,← pullBraiding_map,← pullBraiding_map,e]
  apply braiding_eq
  intro X Y
  let x := F.objObjPreimageIso X
  let y := F.objObjPreimageIso Y
  apply (cancel_epi (x.hom ⊗ₘ y.hom)).mp
  rw [@braiding_naturality D _ _ b,@braiding_naturality D _ _ c,t]

end CatLib
