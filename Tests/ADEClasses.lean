/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:17:03 +08:00
-/
import CatLib.Models.SlTwo.ExtensionClasses

/-! # Complete invariants for ADE module and algebra classes -/

open CategoryTheory MonoidalCategory CatLib SlTwo SlTwo.SU2 SemisimpleModuleModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)

example (r : ℕ) :
    IsModuleRank k r ↔ ∃! q, (moduleClassesEquiv hk q).val = r :=
  (module_classifiedBy_rank hk).existsUnique_class_iff r

example (r : ℕ) :
    IsExtensionRank k r ↔ ∃! q : CondensableAlgebraClass ℂ (SU2 k),
      (extensionClassesEquiv k q).val = r :=
  (extension_classifiedBy_rank k).existsUnique_class_iff r

example {M : Type*} [Category* M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction (SU2 k) M] [LinearModuleCategory (SU2 k) M ℂ]
    [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=M))
    (A : Mon (SU2 k)) (h : IsConnectedEtaleAlgebraObject ℂ A.X) :
    moduleClassOf hk ss irr = extensionToModuleClass hk (CondensableAlgebraClass.of h) ↔
      Nonempty (ModuleEquivalence (SU2 k) M (RightModules A.X)) := by
  rw [extensionToModuleClass_of hk A h,moduleClassOf_eq_mk_iff]
  rfl

example (i : {r // IsExtensionRank k r}) :
    let A := (extension_classifiedBy_rank k).representative i
    Nat.card (SimpleClass (RightModules A.obj.X)) = i.val :=
  (extension_classifiedBy_rank k).label_representative i

/-- The E₇ module category cannot be presented by any connected étale algebra. -/
example :
    Quotient.mk _ (rightModuleModel E7.algebra E7.separable E7.connected) ∉
      Set.range (extensionToModuleClass (k:=16) (by decide)) := by
  rw [mem_range_extensionToModuleClass,moduleClassesEquiv_mk]
  change ¬ IsExtensionRank 16 (Nat.card (SimpleClass (RightModules E7.algebra.X)))
  rw [E7.rank]
  decide

example :
    (extensionClassesEquiv 28).symm ⟨8,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩ =
      CondensableAlgebraClass.of E8.etale := by
  apply (extensionClassesEquiv 28).symm_apply_eq.mpr
  exact Subtype.ext E8.rank.symm

example : ∃! q : CondensableAlgebraClass ℂ (SU2 0), (extensionClassesEquiv 0 q).val = 1 :=
  ((extension_classifiedBy_rank 0).existsUnique_class_iff 1).mp (Or.inl rfl)

#print axioms CatLib.ClassifiedBy.classesEquiv
#print axioms CatLib.SlTwo.SU2.moduleClassesEquiv
#print axioms CatLib.SlTwo.SU2.moduleClassOf_eq_iff
#print axioms CatLib.SlTwo.SU2.extensionClassesEquiv
#print axioms CatLib.SlTwo.SU2.mem_range_extensionToModuleClass
