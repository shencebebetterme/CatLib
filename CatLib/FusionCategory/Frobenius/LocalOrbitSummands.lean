/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:48:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalOrbit

/-! # The component EJ as direct summands

For a semisimple module category, membership in the orbit component
is equivalent to splitting off a single translate of the generator.
The other simple labels support a stable complementary subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable (C : Type*) [Category* C] [FusionCategory ℂ C]
    {M : Type*} [Category* M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    (ss : ∀ Y : M, IsFiniteSemisimple Y) (J : M) [Simple J]

include ss in
/-- Take a direct sum of translates surjecting onto the simple summands.
Semisimplicity splits all these maps, including after taking their sum. -/
theorem orbit_iff_retract (K : M) :
    orbit C J K ↔ ∃ X : C, Nonempty (Retract K (X ⊙ₗ J)) := by
  constructor
  · intro hk
    obtain ⟨n, v, ⟨e⟩⟩ := (ss K).exists_rep_decomposition
    let V := fun j => (v j).rep
    have ex : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple ss _
    have reach (j : Fin n) : ActionReachable C (SimpleClass.of J) (v j) :=
      (simpleSupportIn_rep_iff _ _).mp
        ((orbit C J).prop_of_mono (biproduct.ι V j ≫ e.inv) hk)
    choose X f epi using fun j => (reach j).exists_translate_epi ℂ ex
    let F := actionRight C J
    let : F.Additive := Functor.additive_of_preserves_binary_products _
    let p (j : Fin n) : F.obj (X j) ⟶ V j :=
      ((actionLeft M (X j)).mapIso (SimpleClass.repOfIso J)).inv ≫ f j
    let (j : Fin n) : Epi (f j) := epi j
    let (j : Fin n) : Epi (p j) := by unfold p; infer_instance
    let (j : Fin n) : IsSplitEpi (p j) := (ss _).isSplitEpi _
    let r : Retract (⨁ V) (⨁ (F.obj ∘ X)) := {
      i := biproduct.map (fun j => section_ (p j))
      r := biproduct.map p
      retract := by
        apply biproduct.hom_ext
        intro j
        simp }
    exact ⟨⨁ X, ⟨((Retract.ofIso e).trans r).trans (Retract.ofIso (F.mapBiproduct X).symm)⟩⟩
  · rintro ⟨X, ⟨r⟩⟩
    exact (orbit C J).prop_of_mono r.i (stable C J X J (base C J).property)

/-- The complement is taken on simple classes. A general object may
have summands on both sides of the decomposition. -/
abbrev orbitComplement :=
  simpleSupportIn {i | ¬ ActionReachable C (SimpleClass.of J) i}

include ss in
theorem stable_complement : IsModuleSubcategory C (orbitComplement C J) := by
  have ex : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple ss _
  have h : IsActionStableSet C {i | ¬ ActionReachable C (SimpleClass.of J) i} :=
    fun _ _ hi ij hj => hi (hj.trans (ij.symm ℂ ex))
  exact h.isModuleSubcategory ℂ

end CatLib.Frobenius.Local
