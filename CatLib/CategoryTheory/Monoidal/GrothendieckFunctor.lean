/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from the Grothendieck ring file of quantum-topology.
-/
module

public import CatLib.CategoryTheory.Monoidal.Grothendieck
public import CatLib.CategoryTheory.Abelian.Finite

/-! # Generators and functoriality of the Grothendieck ring -/

@[expose] public section
noncomputable section
namespace CatLib.GrothendieckRing
open CategoryTheory Limits MonoidalCategory

variable {C D E : Type*} [Category* C] [HasZeroMorphisms C] [MonoidalCategory C]
  [Category* D] [HasZeroMorphisms D] [MonoidalCategory D]
  [Category* E] [HasZeroMorphisms E] [MonoidalCategory E]

/-- The distinguished subset of simple classes. -/
def simpleClasses (C : Type*) [Category* C] [HasZeroMorphisms C] [MonoidalCategory C] :
    Set (GrothendieckRing C) :=
  {x | ∃ X : C, Simple X ∧ x = of X}

/-- The subset can be indexed by the skeleton of the simple full subcategory. -/
theorem simpleClasses_eq_range :
    simpleClasses C = Set.range (fun i : SimpleClass C => of i.rep) := by
  ext x
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨.of X, of_iso (SimpleClass.repOfIso X)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.rep, inferInstance, rfl⟩

/-- The lift specialized to multiplicative invariants of the skeleton. -/
def liftSkeleton {R : Type*} [Ring R] (φ : Skeleton C →* R)
    (h : ∀ S : ShortComplex C, S.ShortExact →
      φ (toSkeleton S.X₂) = φ (toSkeleton S.X₁) + φ (toSkeleton S.X₃)) :
    GrothendieckRing C →+* R :=
  lift (fun X => φ (toSkeleton X))
    (fun e => congrArg φ (toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩)) h
    (fun X Y => by rw [Skeleton.toSkeleton_tensorObj, map_mul])
    (by rw [← Skeleton.one_eq, map_one])

@[simp] theorem liftSkeleton_of {R : Type*} [Ring R] (φ : Skeleton C →* R)
    (h : ∀ S : ShortComplex C, S.ShortExact →
      φ (toSkeleton S.X₂) = φ (toSkeleton S.X₁) + φ (toSkeleton S.X₃)) (X : C) :
    liftSkeleton φ h (of X) = φ (toSkeleton X) :=
  lift_of _ _ _ _ _ _

/-- To induce a map of rings one needs only exactness and objectwise
comparison isomorphisms. Coherence of the comparisons is unnecessary. -/
def mapOfIso (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (ex : ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact)
    (mul : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (unit : 𝟙_ D ≅ F.obj (𝟙_ C)) :
    GrothendieckRing C →+* GrothendieckRing D :=
  lift (fun X => of (F.obj X)) (fun e => of_iso (F.mapIso e))
    (fun S h => of_shortExact _ (ex S h))
    (fun X Y => (of_iso (mul X Y).symm).trans (of_tensor _ _))
    ((of_iso unit.symm).trans of_unit)

@[simp] theorem mapOfIso_of (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (ex mul unit) (X : C) :
    mapOfIso F ex mul unit (of X) = of (F.obj X) :=
  lift_of _ _ _ _ _ _

/-- The map induced by an exact monoidal functor. -/
def map (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    GrothendieckRing C →+* GrothendieckRing D :=
  mapOfIso F (fun _ h => h.map_of_exact F) (Functor.Monoidal.μIso F) (Functor.Monoidal.εIso F)

@[simp] theorem map_of (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : C) :
    map F (of X) = of (F.obj X) :=
  mapOfIso_of _ _ _ _ _

@[simp] theorem map_id : map (𝟭 C) = RingHom.id (GrothendieckRing C) :=
  ringHom_ext fun X => by rw [map_of, RingHom.id_apply, Functor.id_obj]

theorem map_comp (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.Monoidal] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    map (F ⋙ G) = (map G).comp (map F) :=
  ringHom_ext fun X => by rw [map_of, RingHom.comp_apply, map_of, map_of, Functor.comp_obj]

end CatLib.GrothendieckRing
