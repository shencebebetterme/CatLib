/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:26:48 +08:00
-/
import CatLib.FusionCategory.Pointed.EtaleCore

/-! # The largest pointed subalgebra of a connected étale algebra -/

open CatLib CatLib.PointedBraiding CatLib.CondensableAlgebraClass CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A)
include a

example :
    letI := finiteUnits k C
    ∃ x : CondensableAlgebraClass k C,
      IsGreatest {y | y ∈ Set.range (ofIsotropic k C) ∧ y ≤ of a} x ∧
      fpDim x = Nat.card a.invertibleSupport ∧
      (x = of a ↔ pointedSubcategory A) := by
  let := finiteUnits k C
  let H := support (of a)
  refine ⟨ofIsotropic k C H, ⟨⟨Set.mem_range_self _,
    ofIsotropic_gc.l_u_le _⟩, ?_⟩, fpDim_ofIsotropic H, ?_⟩
  · rintro _ ⟨⟨K, rfl⟩, le⟩
    exact (ofIsotropic k C).monotone ((ofIsotropic_gc K _).mp le)
  · exact (ofIsotropic_eq_of_iff H a).trans ⟨And.left, fun h => ⟨h,rfl⟩⟩

omit [CharZero k] in
example (np : ¬ pointedSubcategory A) :
    (Nat.card a.invertibleSupport : ℝ) < fusionFPDim k A :=
  lt_of_le_of_ne a.card_invertibleSupport_le (fun eq => np (a.card_invertibleSupport_eq_iff.mp eq))

omit [CharZero k] in
example {B : C} [MonObj B] (b : IsConnectedEtaleAlgebraObject k B)
    (pt : pointedSubcategory B) :
    of b ≤ of a ↔ b.invertibleSupport ≤ a.invertibleSupport :=
  b.le_iff_of_pointed a pt

omit [CharZero k] in
example {B : C} [MonObj B] (b : IsConnectedEtaleAlgebraObject k B)
    (pt : pointedSubcategory B) :
    (∃ f : B ⟶ A, IsMonHom f ∧ Mono f) ↔ b.invertibleSupport ≤ a.invertibleSupport :=
  b.embedding_iff_of_pointed a pt
