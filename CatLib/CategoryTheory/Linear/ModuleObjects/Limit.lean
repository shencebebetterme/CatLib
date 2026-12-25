/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:14:53 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Colimit

/-! # Limits of module objects are computed in the underlying category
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

/-- A cone of equivariant arrows is limiting if its underlying cone is. -/
def limitOfForget {s : Cone F} (hs : IsLimit ((forget k K C).mapCone s)) : IsLimit s where
  lift t := ⟨hs.lift ((forget k K C).mapCone t), fun a => by
    apply hs.hom_ext
    intro j
    change (_ ≫ _) ≫ hom (s.π.app j) = (_ ≫ _) ≫ hom (s.π.app j)
    have e (j : J) : hs.lift ((forget k K C).mapCone t) ≫ hom (s.π.app j) =
        hom (t.π.app j) := hs.fac _ j
    erw [assoc, e, assoc, comm (s.π.app j), ← assoc, e, ← comm]
    rfl⟩
  fac t j := ext (hs.fac ((forget k K C).mapCone t) j)
  uniq t m h := ext (hs.uniq ((forget k K C).mapCone t) (hom m) (fun j => congrArg hom (h j)))

namespace Limit
variable {s : Cone (F ⋙ forget k K C)} (hs : IsLimit s)

def translated (s : Cone (F ⋙ forget k K C)) (a : K) : Cone (F ⋙ forget k K C) where
  pt := s.pt
  π := {
    app j := s.π.app j ≫ ((F.obj j).ρ a).asHom
    naturality i j f := by
      change 𝟙 _ ≫ _ = (_ ≫ _) ≫ hom (F.map f)
      have e : s.π.app i ≫ hom (F.map f) = s.π.app j := s.w f
      erw [id_comp, assoc, comm, ← assoc, e] }

def act (a : K) : s.pt ⟶ s.pt := hs.lift (translated s a)

@[reassoc] theorem act_π (j : J) (a : K) :
    act hs a ≫ s.π.app j = s.π.app j ≫ ((F.obj j).ρ a).asHom :=
  hs.fac (translated s a) j

def action : K →ₐ[k] End s.pt where
  toFun a := .of (act hs a)
  map_one' := by
    apply End.ext
    apply hs.hom_ext
    intro j
    change act hs 1 ≫ _ = 𝟙 _ ≫ _
    erw [act_π, map_one, End.one_asHom, id_comp, comp_id]
  map_zero' := by
    apply End.ext
    apply hs.hom_ext
    intro j
    change act hs 0 ≫ _ = 0 ≫ _
    erw [act_π, map_zero, End.zero_asHom, zero_comp, comp_zero]
  map_mul' a b := by
    apply End.ext
    apply hs.hom_ext
    intro j
    change act hs (a*b) ≫ _ = (act hs b ≫ act hs a) ≫ _
    erw [act_π, assoc, act_π, act_π_assoc, map_mul, End.mul_asHom]
  map_add' a b := by
    apply End.ext
    apply hs.hom_ext
    intro j
    change act hs (a+b) ≫ _ = (act hs a + act hs b) ≫ _
    erw [act_π, Preadditive.add_comp, act_π, act_π, map_add, End.add_asHom, Preadditive.comp_add]
  commutes' b := by
    apply End.ext
    apply hs.hom_ext
    intro j
    change act hs (algebraMap k K b) ≫ _ = (b • 𝟙 _) ≫ _
    erw [act_π, Algebra.algebraMap_eq_smul_one, map_smul, map_one, End.smul_asHom,
      End.one_asHom, Linear.smul_comp, id_comp, Linear.comp_smul, comp_id]

def cone : Cone F where
  pt := ⟨_, action hs⟩
  π := {
    app j := ⟨s.π.app j, fun a => act_π hs j a⟩
    naturality i j f := by
      erw [CategoryTheory.Functor.const_obj_map, id_comp]
      exact ext (s.w f).symm }

instance creates : CreatesLimit F (forget k K C) :=
  createsLimitOfReflectsIso (fun _ t =>
    { liftedCone := cone t, validLift := Iso.refl _, makesLimit := limitOfForget t })

end Limit

instance createsLimits : CreatesLimitsOfSize.{u,v} (forget k K C) where
  CreatesLimitsOfShape := ⟨Limit.creates⟩

instance hasLimitsOfShape [HasLimitsOfShape J C] :
    HasLimitsOfShape J (ModuleObjects k K C) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget k K C)

instance hasFiniteLimits [HasFiniteLimits C] : HasFiniteLimits (ModuleObjects k K C) where
  out _ := inferInstance

instance preservesFiniteLimits [HasFiniteLimits C] :
    PreservesFiniteLimits (forget k K C) where
  preservesFiniteLimits _ := inferInstance

end CatLib.ModuleObjects
