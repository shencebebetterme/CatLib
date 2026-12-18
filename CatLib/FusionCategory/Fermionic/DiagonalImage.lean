/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:28:39 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.DiagonalAlgebra

/-! # Transporting a diagonal algebra to a product of extensions -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
open DeligneTensorProduct FusionImage
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2200000
attribute [local instance] fusionProductCategory productBraiding centerRigid
variable (B : SuperWitt.Model ℂ) [Fintype (SimpleClass B.C)]
  {E : Type 1} [Category.{0} E] [BraidedFusionCategory ℂ E]
  (F : B.C ⥤ E) [F.Braided] [F.Additive] [F.Linear ℂ]
  (G : B.reverse.C ⥤ E) [G.Braided] [G.Additive] [G.Linear ℂ]

omit [F.Braided] [F.Additive] [F.Linear ℂ] [G.Braided] [G.Additive] [G.Linear ℂ] in
private theorem map_algebra {P : Type 1} [Category.{0} P] [BraidedFusionCategory ℂ P]
    (R : P ⥤ E) [R.Braided] [R.Additive] (L : Mon P) (h : IsConnectedEtaleAlgebraObject ℂ L.X)
    (V : SimpleClass B.C → P) (v : L.X ≅ ⨁ V)
    (w : ∀ i, R.obj (V i) ≅ F.obj i.rep ⊗ G.obj (fusionDualClass ℂ i).rep) :
    ∃ A : Mon E, IsCommMonObj A.X ∧ IsSeparableAlgebraObject A.X ∧
      Nonempty (A.X ≅ ⨁ fun i : SimpleClass B.C => F.obj i.rep ⊗
        G.obj (fusionDualClass ℂ i).rep) := by
  let := h.1.1
  have : PreservesBiproduct V R := by
    refine ⟨fun hb => ⟨isBilimitOfTotal _ ?_⟩⟩
    simp_rw [R.mapBicone_π, R.mapBicone_ι, ← R.map_comp]
    erw [← R.map_sum, ← R.map_id, IsBilimit.total hb]
  exact ⟨R.mapMon.obj L, inferInstanceAs (IsCommMonObj (R.obj L.X)), h.1.2.map R L.X,
    ⟨R.mapIso v ≪≫ R.mapBiproduct V ≪≫ biproduct.mapIso w⟩⟩

/-- The canonical diagonal object is a commutative separable algebra in
any target of two centralizing braided functors with opposite braidings. -/
theorem diagonal_image (c : ∀ V W, Centralizes (F.obj V) (G.obj W)) :
    ∃ A : Mon E, IsCommMonObj A.X ∧ IsSeparableAlgebraObject A.X ∧
      Nonempty (A.X ≅ ⨁ fun i : SimpleClass B.C => F.obj i.rep ⊗
        G.obj (fusionDualClass ℂ i).rep) := by
  let := FusionCategory.center ℂ B.C
  let := BraidedFusionCategory.ofExisting ℂ (Center B.C)
  let P := FusionProduct ℂ B.C B.reverse.C
  let T := ofFusion ℂ B.C B.reverse.C
  let := BraidedFusionCategory.ofExisting ℂ P
  let := B.positive.additive
  let := B.positive.linear
  let := B.positive.braided
  let := B.negative.additive
  let := B.negative.linear
  let := B.negative.braided
  let H := pairBilinear ℂ (C := B.C) (D := B.reverse.C) (E := Center B.C) B.positive.F B.negative.F
  have central (V W : B.C) : Centralizes (B.positive.F.obj V) (B.negative.F.obj W) :=
    (reverse_essImage_iff (C := B.C) _).mp (B.negative.F.obj_mem_essImage W) V
  let : H.obj.Braided := pairBraided B.positive.F B.negative.F central
  let J := (T.lift H).obj
  let : J.Braided := braidedLift H
  let : J.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift H).property.1
  let : J.Linear ℂ := (T.lift H).property.2
  have e (V W : B.C) : (J.obj (T.tensor.obj.obj (V,W))).1 ≅ V ⊗ W :=
    (Center.forget B.C).mapIso ((T.liftIso H).app (V,W))
  obtain ⟨L,h,⟨v⟩⟩ := diagonal_algebra B T J e
  let K := pairBilinear ℂ F G
  let : K.obj.Braided := pairBraided F G c
  let R := (T.lift K).obj
  let : R.Braided := braidedLift K
  let : R.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift K).property.1
  let V := fun i : SimpleClass B.C => T.tensor.obj.obj (i.rep,(fusionDualClass ℂ i).rep)
  exact map_algebra B F G R L h V v fun i => (T.liftIso K).app (i.rep,(fusionDualClass ℂ i).rep)

end CatLib.Fermionic
