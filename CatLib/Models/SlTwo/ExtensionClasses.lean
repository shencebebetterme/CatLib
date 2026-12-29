/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:15:44 +08:00
-/
module

public import CatLib.Models.SlTwo.ExtensionRealization
public import CatLib.Models.SlTwo.ModuleClasses

/-! # ADE labels for connected étale algebra classes

At every level the rank invariant classifies CatLib's condensable
algebra classes. At positive level forgetting the algebra and retaining
its module category embeds these classes into the module classification.
The image consists of the A, even D, E₆ and E₈ ranks.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory SemisimpleModuleModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ}

/-- The four alternatives in `extension_classification`. -/
abbrev IsExtensionRank (k r : ℕ) : Prop :=
  r = k+1 ∨ (4 ≤ k ∧ 4 ∣ k ∧ r = k/2+2) ∨ (k = 10 ∧ r = 6) ∨ (k = 28 ∧ r = 8)

theorem mon_iso_iff_module_rank {A B : Mon (SU2 k)}
    (ha : IsConnectedEtaleAlgebraObject ℂ A.X) (hb : IsConnectedEtaleAlgebraObject ℂ B.X) :
    Nonempty (A ≅ B) ↔
      Nat.card (SimpleClass (RightModules A.X)) = Nat.card (SimpleClass (RightModules B.X)) := by
  refine ⟨?_,mon_iso_of_module_rank ha hb⟩
  rintro ⟨i⟩
  exact Nat.card_congr (SimpleClass.equivOfEquivalence (RightModules.restrictIsoEquivalence i.symm))

theorem extension_classifiedBy_rank (k : ℕ) :
    ClassifiedBy (isIsomorphicSetoid (condensableAlgebras ℂ (SU2 k)).FullSubcategory)
      (fun A => Nat.card (SimpleClass (RightModules A.obj.X))) (IsExtensionRank k) where
  exists_iff r := by
    constructor
    · intro h
      obtain ⟨A,ha,size,_⟩ := (extension_classification k r).mpr h
      exact ⟨⟨A,ha⟩,size⟩
    · rintro ⟨A,rfl⟩
      exact (extension_classification k _).mp ⟨A.obj,A.property,rfl,
        fun B h e => mon_iso_of_module_rank h A.property e⟩
  equiv_iff A B :=
    Quotient.eq.symm.trans ((CondensableAlgebraClass.of_eq_of_iff
      (A := A.obj.X) (B := B.obj.X) A.property B.property).trans
        (mon_iso_iff_module_rank A.property B.property))

/-- Algebra isomorphism classes, including level zero. -/
def extensionClassesEquiv (k : ℕ) :
    CondensableAlgebraClass ℂ (SU2 k) ≃ {r // IsExtensionRank k r} :=
  (extension_classifiedBy_rank k).classesEquiv

@[simp] theorem extensionClassesEquiv_of {A : SU2 k} [MonObj A]
    (h : IsConnectedEtaleAlgebraObject ℂ A) :
    (extensionClassesEquiv k (CondensableAlgebraClass.of h)).val =
      Nat.card (SimpleClass (RightModules A)) := rfl

theorem IsExtensionRank.module {r : ℕ} (h : IsExtensionRank k r) : IsModuleRank k r := by
  unfold IsExtensionRank at h
  unfold IsModuleRank
  rw [Nat.even_iff]
  omega

variable (hk : 1 ≤ k)

/-- Passage to right modules, expressed on the two quotients. -/
def extensionToModuleClass :
    CondensableAlgebraClass ℂ (SU2 k) ↪ Quotient (moduleSetoid.{1} ℂ (SU2 k)) where
  toFun x := (moduleClassesEquiv hk).symm
    ⟨(extensionClassesEquiv k x).val,(extensionClassesEquiv k x).property.module⟩
  inj' _ _ h := (extensionClassesEquiv k).injective
    (Subtype.ext (congrArg (@Subtype.val ℕ (IsModuleRank k)) ((moduleClassesEquiv hk).symm.injective h)))

@[simp] theorem moduleClassesEquiv_extensionToModuleClass (x : CondensableAlgebraClass ℂ (SU2 k)) :
    (moduleClassesEquiv hk (extensionToModuleClass hk x)).val = (extensionClassesEquiv k x).val :=
  congrArg Subtype.val ((moduleClassesEquiv hk).apply_symm_apply _)

@[simp] theorem extensionToModuleClass_of (A : Mon (SU2 k))
    (h : IsConnectedEtaleAlgebraObject ℂ A.X) :
    extensionToModuleClass hk (CondensableAlgebraClass.of h) =
      Quotient.mk _ (rightModuleModel A h.1.2 h.2) := by
  apply (moduleClassesEquiv hk).injective
  apply Subtype.ext
  rw [moduleClassesEquiv_extensionToModuleClass,extensionClassesEquiv_of,moduleClassesEquiv_mk]

/-- The module class comes from a connected étale algebra precisely for
the indicated sublist of ADE ranks. -/
theorem mem_range_extensionToModuleClass (y : Quotient (moduleSetoid.{1} ℂ (SU2 k))) :
    y ∈ Set.range (extensionToModuleClass hk) ↔ IsExtensionRank k (moduleClassesEquiv hk y).val := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [moduleClassesEquiv_extensionToModuleClass]
    exact (extensionClassesEquiv k x).property
  · intro h
    refine ⟨(extensionClassesEquiv k).symm ⟨_,h⟩,(moduleClassesEquiv hk).injective
      (Subtype.ext ?_)⟩
    rw [moduleClassesEquiv_extensionToModuleClass,Equiv.apply_symm_apply]

end CatLib.SlTwo.SU2
