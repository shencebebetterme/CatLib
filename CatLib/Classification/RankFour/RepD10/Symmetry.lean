/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:49:59 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.Twist

/-! # Symmetry and the Müger center of the three dihedral models

A proper fusion subcategory contains no doublet. Thus the Müger center
of a nonsymmetric realization is exactly its two invertibles. Symmetry
occurs precisely at the zero form.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
local notation "T" => RankFour.Model.repD10.table

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)

include h

theorem proper_pointed (S : ClosedSimpleClasses ℂ C) (proper : S ≠ ⊤) :
    S ≤ invertibles ℂ C := by
  have sq (i j : Fin 4) (hi : S.mem (e i)) (nz : T i i j ≠ 0) : S.mem (e j) :=
    S.mul _ _ _ hi hi (show categoryTable ℂ e i i j ≠ 0 by rwa [h])
  intro i hi
  apply (invertible_iff h i).mpr
  obtain ⟨a,rfl⟩ := e.surjective i
  by_contra ne
  have both : S.mem (e 2) ∧ S.mem (e 3) := by
    fin_cases a
    · exact (ne (.inl rfl)).elim
    · exact (ne (.inr rfl)).elim
    · exact ⟨hi,sq 2 3 hi (by decide +kernel)⟩
    · exact ⟨sq 3 2 hi (by decide +kernel),hi⟩
  apply proper
  apply top_unique
  intro j _
  obtain ⟨b,rfl⟩ := e.surjective j
  fin_cases b
  · exact sq 2 0 both.1 (by decide +kernel)
  · exact sq 2 1 both.1 (by decide +kernel)
  · exact both.1
  · exact both.2

variable [BraidedCategory C]

theorem symmetric_iff (r : RibbonStructure C) :
    (∀ X Y : C, Centralizes X Y) ↔ twistScalar ℂ r (e 2) = 1 := by
  constructor
  · intro sym
    let := BraidedFusionCategory.ofExisting ℂ C
    let : SymmetricCategory C := { symmetry := sym }
    rw [(subsingleton_ribbon h).elim r (symmetricRibbon C)]
    exact twistScalar_of_iso _ _ (Iso.refl _) (by rw [one_smul]; rfl)
  · intro one
    have z := (has_phase h r).one_iff.mp one
    have triv : r.θ.hom = 𝟙 _ := by
      apply Semisimple.additive_natTrans_ext (IsMultifusionCategory.semisimple (k := ℂ))
      intro i
      rw [← twistScalar_smul_id ℂ r i,twist_trivial h r z,one_smul]
      rfl
    intro X Y
    have eq := r.tensor X Y
    rw [triv] at eq
    change 𝟙 (X ⊗ Y) = (doubleBraiding X Y).hom ≫ (𝟙 X ⊗ₘ 𝟙 Y) at eq
    simp at eq
    exact eq.symm

theorem symmetric_iff_zero : (∀ X Y : C, Centralizes X Y) ↔ parameter h = 0 := by
  obtain ⟨r⟩ := exists_ribbon h
  exact (symmetric_iff h r).trans (has_phase h r).one_iff

omit h in
theorem model_symmetric_iff (t : Fin 3) : (∀ X Y : Model t, Centralizes X Y) ↔ t = 0 := by
  rw [symmetric_iff_zero (model_table t).choose_spec,parameter_model]

theorem center_eq_pointed_iff :
    letI := BraidedFusionCategory.ofExisting ℂ C
    centralizerClasses ℂ (⊤ : ObjectProperty C) = invertibles ℂ C ↔ parameter h ≠ 0 := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let Z := centralizerClasses ℂ (⊤ : ObjectProperty C)
  constructor
  · intro hz zero
    have mem : Z.mem (e 2) := fun X _ => (symmetric_iff_zero h).mpr zero _ X
    change (centralizerClasses ℂ (⊤ : ObjectProperty C)).mem (e 2) at mem
    rw [hz] at mem
    have d := (invertible_iff h _).mp mem
    simp at d
  · intro nz
    apply le_antisymm _ (transparent h)
    apply proper_pointed h
    intro eq
    apply nz
    apply (symmetric_iff_zero h).mp
    intro X Y
    have w : Z.property X := by simp [Z,eq,property_top]
    rw [show Z.property = _ from centralizerClasses_property ℂ (⊤ : ObjectProperty C)] at w
    exact w Y trivial

end CatLib.RankFour.RepD10
