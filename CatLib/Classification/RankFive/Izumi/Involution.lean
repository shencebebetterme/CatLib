/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:54:47 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.CentralBoson
public import CatLib.Classification.RankFive.Sphericality
public import CatLib.FusionCategory.Grothendieck.GaloisTables
public import CatLib.FusionCategory.Pointed.InvertibleLabels

/-! # The intrinsic central involution for every realization

The central object, its square and its self-crossing belong to the underlying
monoidal category and survive scalar conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

local notation "T" => table Model.izumiEquivariantization
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable ℂ e = T)
local notation "L" => SimpleClass (Center C)

include h

/-- The sign has a central lift of order two and trivial self-braiding. -/
theorem central_involution :
    ∃ z : L, Nonempty (z.rep.1 ≅ (e 1).rep) ∧
      Nonempty (z.rep ⊗ z.rep ≅ 𝟙_ (Center C)) ∧ (β_ z.rep z.rep).hom = 𝟙 _ := by
  obtain ⟨σ,pu⟩ := (RankFive.spherical_and_pseudoUnitary (C := C)
    ((Nat.card_congr e.symm).trans (Nat.card_fin _))).2
  have k := (conjugate_categoryTable σ.toRingEquiv e).trans h
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  let := SimpleClass.fintype ℂ C
  let := fusionCategory_center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs,hp⟩ := pu.existsUnique_positivePivot.exists
  obtain ⟨z,s⟩ := sign_row k p hs hp
  exact ⟨z,sign_iso s,central_square k s,central_self k p hs hp s⟩

theorem invertible_iff (i : SimpleClass C) :
    IsTensorInvertible i.rep ↔ i = e 0 ∨ i = e 1 := by
  obtain ⟨j,rfl⟩ := e.surjective i
  constructor
  · intro a
    have d := fusionFPDim_rep_of_invertible ℂ _ a
    rw [dimension h] at d
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · norm_num [extremalDimension,extremalCoordinates,Zsqrtd.toReal_apply] at d
    · norm_num [extremalDimension,extremalCoordinates,Zsqrtd.toReal_apply] at d
      linarith [Real.sqrt_nonneg 3]
    · norm_num [extremalDimension,extremalCoordinates,Zsqrtd.toReal_apply] at d
      linarith [Real.sqrt_nonneg 3]
  · intro a
    apply tensorInvertible_of_fusionFPDim_sq ℂ
    rw [dimension h]
    simp only [Equiv.apply_eq_iff_eq] at a
    rcases a with rfl|rfl <;> norm_num [extremalDimension,extremalCoordinates,Zsqrtd.toReal_apply]

theorem pointed_mass [Fintype (SimpleClass C)] : (invertibles ℂ C).fpDim = 2 := by
  rw [fpDim_eq_card_of_invertible ℂ _ (fun _ a => a)]
  have f : Finset.univ.filter (invertibles ℂ C).mem = {e 0,e 1} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    exact invertible_iff h i
  rw [f]
  simp

end CatLib.RankFive.Izumi
