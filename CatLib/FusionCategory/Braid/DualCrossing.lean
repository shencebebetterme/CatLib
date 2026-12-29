/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:07:35 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.BraidedMate
public import CatLib.TensorCategory.ProdBraided.Laws
public import CatLib.Modular.CrossingSpectrum

/-! # Crossing scalars paired by an order-two transparent line

When the dual of a simple object `Y` is obtained by tensoring with a
boson `g`, the `Y` and `Yᘁ` channels of its square have the same crossing
scalar. Only centrality with `Y` is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory Pivotal CenterInduction
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] {g Y W : C}

/-- Moving the two copies of a boson past a centralizing object and
cancelling them intertwines the self-crossings. -/
theorem self_crossing_tensor_boson (swap : g ⊗ Y ≅ W) (sq : g ⊗ g ≅ 𝟙_ C)
    (central : Centralizes g Y) (boson : (β_ g g).hom = 𝟙 _) :
    ∃ d : W ⊗ W ≅ Y ⊗ Y, (β_ W W).hom ≫ d.hom = d.hom ≫ (β_ Y Y).hom := by
  let := TensorCategory.isIso_tensorμ g Y g Y
  let b := (β_ Y Y).hom
  have c := (TensorCategory.tensorμ_comp_braiding_iff g Y g Y).mpr
    (by rw [show (β_ g Y).hom ≫ (β_ Y g).hom = 𝟙 _ from central]; simp)
  rw [boson,id_tensorHom] at c
  have tail : (g ⊗ g) ◁ b ≫ sq.hom ▷ (Y ⊗ Y) ≫ (λ_ (Y ⊗ Y)).hom =
      sq.hom ▷ (Y ⊗ Y) ≫ (λ_ (Y ⊗ Y)).hom ≫ b := by
    rw [← Category.assoc,whisker_exchange,Category.assoc,leftUnitor_naturality]
  refine ⟨(swap.symm ⊗ᵢ swap.symm) ≪≫ asIso (tensorμ g Y g Y) ≪≫
    whiskerRightIso sq (Y ⊗ Y) ≪≫ λ_ _,?_⟩
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, asIso_hom, whiskerRightIso_hom]
  rw [← Category.assoc,← braiding_naturality,Category.assoc,
    ← Category.assoc (β_ _ _).hom,← c]
  simp only [Category.assoc]
  rw [tail]

/-- A split channel and its mate have matching scalar when the
duality is given by tensoring with an order-two boson. -/
theorem dual_crossing_eq [ExactPairing Y W] [Simple W]
    (swap : g ⊗ Y ≅ W) (sq : g ⊗ g ≅ 𝟙_ C)
    (central : Centralizes g Y) (boson : (β_ g g).hom = 𝟙 _)
    (w : k) {a b : k} (i : Y ⟶ Y ⊗ Y) (p : Y ⊗ Y ⟶ Y) (split : i ≫ p = 𝟙 _)
    (first : i ≫ (w • (β_ Y Y).hom) = a • i)
    (second : ∀ f : W ⟶ Y ⊗ Y, f ≫ (w • (β_ Y Y).hom) = b • f) : a = b := by
  obtain ⟨d,eq⟩ := self_crossing_tensor_boson swap sq central boson
  let u := rightMate (Y ⊗ Y) (W ⊗ W) Y W p
  let v := rightMate Y W (Y ⊗ Y) (W ⊗ W) i
  have uv : u ≫ v = 𝟙 W := by
    unfold u v
    rw [← rightMate_comp,split,rightMate_id]
  have l : u ≫ (w • (β_ W W).hom) ≫ v = a • 𝟙 W := by
    unfold u v
    rw [← rightMate_braiding Y W Y W,← rightMate_smul,← rightMate_comp,← rightMate_comp,
      first,Linear.smul_comp,split,rightMate_smul,rightMate_id]
  have scalar : (w • (β_ W W).hom) ≫ d.hom = d.hom ≫ (w • (β_ Y Y).hom) := by
    rw [Linear.smul_comp,eq,Linear.comp_smul]
  have r := second (u ≫ d.hom)
  rw [Category.assoc,← scalar,← Category.assoc,← Linear.smul_comp] at r
  have ub : u ≫ (w • (β_ W W).hom) = b • u := (cancel_mono d.hom).mp r
  rw [← Category.assoc,ub,Linear.smul_comp,uv] at l
  exact smul_left_injective k (id_nonzero W) l.symm

end CatLib.FusionCenter
