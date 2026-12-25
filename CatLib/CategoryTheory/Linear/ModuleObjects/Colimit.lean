/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:13:56 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Change
public import Mathlib.CategoryTheory.Limits.Creates

/-! # Colimits of module objects are computed in the underlying category
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

variable {J : Type*} [Category* J] {F : J ⥤ ModuleObjects k K C}

instance reflectIso : (forget k K C).ReflectsIsomorphisms where
  reflects {X Y} f h := by
    have : IsIso (hom f) := h
    exact (isoOfUnderlying (M := X) (N := Y) (asIso (hom f)) (comm f)).isIso_hom

/-- A cocone of equivariant arrows is colimiting if its underlying cocone is. -/
def colimitOfForget {s : Cocone F}
    (hs : IsColimit ((forget k K C).mapCocone s)) : IsColimit s where
  desc t := ⟨hs.desc ((forget k K C).mapCocone t), fun a => by
    apply hs.hom_ext
    intro j
    change hom (s.ι.app j) ≫ _ ≫ _ = hom (s.ι.app j) ≫ _ ≫ _
    have e (j : J) : hom (s.ι.app j) ≫ hs.desc ((forget k K C).mapCocone t) =
        hom (t.ι.app j) := hs.fac _ j
    erw [← comm_assoc (s.ι.app j), e, ← assoc, e, comm]
    rfl⟩
  fac t j := ext (hs.fac ((forget k K C).mapCocone t) j)
  uniq t m h := ext (hs.uniq ((forget k K C).mapCocone t) (hom m) (fun j => congrArg hom (h j)))

namespace Colimit
variable {s : Cocone (F ⋙ forget k K C)} (hs : IsColimit s)

def translated (s : Cocone (F ⋙ forget k K C)) (a : K) : Cocone (F ⋙ forget k K C) where
  pt := s.pt
  ι := {
    app j := ((F.obj j).ρ a).asHom ≫ s.ι.app j
    naturality i j f := by
      change hom (F.map f) ≫ _ ≫ _ = _ ≫ 𝟙 _
      have e : hom (F.map f) ≫ s.ι.app j = s.ι.app i := s.w f
      rw [← comm_assoc, e, comp_id] }

def act (a : K) : s.pt ⟶ s.pt := hs.desc (translated s a)

@[reassoc] theorem ι_act (j : J) (a : K) :
    s.ι.app j ≫ act hs a = ((F.obj j).ρ a).asHom ≫ s.ι.app j :=
  hs.fac (translated s a) j

def action : K →ₐ[k] End s.pt where
  toFun a := .of (act hs a)
  map_one' := by
    apply End.ext
    apply hs.hom_ext
    intro j
    change _ ≫ act hs 1 = _ ≫ 𝟙 _
    rw [ι_act, map_one, End.one_asHom, id_comp, comp_id]
  map_zero' := by
    apply End.ext
    apply hs.hom_ext
    intro j
    change _ ≫ act hs 0 = _ ≫ 0
    rw [ι_act, map_zero, End.zero_asHom, zero_comp, comp_zero]
  map_mul' a b := by
    apply End.ext
    apply hs.hom_ext
    intro j
    change _ ≫ act hs (a*b) = _ ≫ act hs b ≫ act hs a
    rw [ι_act, ι_act_assoc, ι_act, map_mul, End.mul_asHom, assoc]
  map_add' a b := by
    apply End.ext
    apply hs.hom_ext
    intro j
    change _ ≫ act hs (a+b) = _ ≫ (act hs a + act hs b)
    rw [ι_act, Preadditive.comp_add, ι_act, ι_act, map_add, End.add_asHom, Preadditive.add_comp]
  commutes' b := by
    apply End.ext
    apply hs.hom_ext
    intro j
    change _ ≫ act hs (algebraMap k K b) = _ ≫ (b • 𝟙 _)
    rw [ι_act, Algebra.algebraMap_eq_smul_one, map_smul, map_one, End.smul_asHom,
      End.one_asHom, Linear.smul_comp, id_comp, Linear.comp_smul, comp_id]

def cocone : Cocone F where
  pt := ⟨_, action hs⟩
  ι := {
    app j := ⟨s.ι.app j, fun a => (ι_act hs j a).symm⟩
    naturality i j f := by
      erw [CategoryTheory.Functor.const_obj_map, comp_id]
      exact ext (s.w f) }

instance creates : CreatesColimit F (forget k K C) :=
  createsColimitOfReflectsIso (fun _ t =>
    { liftedCocone := cocone t, validLift := Iso.refl _, makesColimit := colimitOfForget t })

end Colimit

instance createsColimits : CreatesColimitsOfSize.{u,v} (forget k K C) where
  CreatesColimitsOfShape := ⟨Colimit.creates⟩

instance hasColimitsOfShape [HasColimitsOfShape J C] :
    HasColimitsOfShape J (ModuleObjects k K C) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget k K C)

instance hasFiniteColimits [HasFiniteColimits C] : HasFiniteColimits (ModuleObjects k K C) where
  out _ := inferInstance

instance preservesFiniteColimits [HasFiniteColimits C] :
    PreservesFiniteColimits (forget k K C) where
  preservesFiniteColimits _ := inferInstance

end CatLib.ModuleObjects
