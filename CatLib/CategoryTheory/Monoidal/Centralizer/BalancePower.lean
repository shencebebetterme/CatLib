/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:45:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Period

/-! # Unipotent solutions to a power of the balancing equation -/

@[expose] public section
noncomputable section
namespace CatLib.BraidingPeriod
open CategoryTheory Category MonoidalCategory Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

/-- A natural, uniformly unipotent endomorphism whose tensor defect
is the n-th power of inverse double braiding. -/
structure Balance (C : Type*) [Category* C] [Preadditive C] [MonoidalCategory C]
    [BraidedCategory C] (n : ℕ) where
  app : ∀ X : C, End X
  naturality : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (app Y).asHom = (app X).asHom ≫ f
  tensor : ∀ X Y, (crossing X Y ^ n).asHom ≫ (app (X ⊗ Y)).asHom =
    (app X).asHom ⊗ₘ (app Y).asHom
  unipotent : ∃ m : ℕ, ∀ X, (app X - 1)^m = 0

namespace Balance

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Full] [F.Faithful] {n : ℕ} (t : Balance D n)

def pullApp (X : C) : End X := .of (F.preimage (t.app (F.obj X)).asHom)

omit [Preadditive C] [MonoidalCategory C] [BraidedCategory C] [F.Braided] [F.Additive] [F.Faithful] in
theorem pullApp_map (X : C) : F.map (pullApp F t X).asHom = (t.app (F.obj X)).asHom :=
  F.map_preimage _

theorem pull_tensor (X Y : C) : (crossing X Y ^ n).asHom ≫ (pullApp F t (X ⊗ Y)).asHom =
    (pullApp F t X).asHom ⊗ₘ (pullApp F t Y).asHom := by
  let i := μIso F X Y
  have e : i.hom ≫ F.map (crossing X Y ^ n).asHom =
      (crossing (F.obj X) (F.obj Y) ^ n).asHom ≫ i.hom := by
    have q := congrArg End.asHom (show transport F i (crossing X Y ^ n) =
      crossing (F.obj X) (F.obj Y) ^ n by rw [map_pow,transport_crossing])
    change i.hom ≫ _ ≫ i.inv = _ at q
    rw [← q,assoc,assoc,i.inv_hom_id,comp_id]
  apply F.map_injective
  apply (cancel_epi i.hom).mp
  rw [F.map_comp,pullApp_map,← assoc,e,assoc,t.naturality,← assoc,t.tensor,
    ← pullApp_map F t X,← pullApp_map F t Y]
  exact Functor.LaxMonoidal.μ_natural F _ _

/-- Restrict a solution along a fully faithful additive braided functor. -/
def pull : Balance C n where
  app := pullApp F t
  naturality f := F.map_injective (by
    rw [F.map_comp,F.map_comp,pullApp_map,pullApp_map,t.naturality])
  tensor := pull_tensor F t
  unipotent := by
    obtain ⟨m,hm⟩ := t.unipotent
    refine ⟨m,fun X => ?_⟩
    apply transport_injective F (Iso.refl (F.obj X))
    have e : transport F (Iso.refl (F.obj X)) (pullApp F t X) = t.app (F.obj X) := by
      apply End.ext
      change 𝟙 _ ≫ F.map (pullApp F t X).asHom ≫ 𝟙 _ = _
      rw [id_comp,comp_id,pullApp_map]
    rw [map_pow,map_sub,map_one,e,hm,map_zero]

end Balance
end CatLib.BraidingPeriod
