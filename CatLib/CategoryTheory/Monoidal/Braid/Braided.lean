/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:41:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Category

/-! # The braiding of the Artin category

The two hexagon laws split a block crossing into two smaller ones,
and naturality slides the internal braids through the crossing.
-/

@[expose] public section
noncomputable section
namespace CatLib.Braid
open CategoryTheory MonoidalCategory ArtinBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {W X Y Z : Braid}

theorem placed_whiskerLeft (N i : ℕ) (X : Braid) (f : Y ⟶ Z) (h : i + (X.size + Y.size) ≤ N) :
    placed N i (X ◁ f) = placed N i f := by
  rw [← id_tensorHom, placed_tensor N i _ _ h, placed_id, one_mul]

theorem placed_whiskerRight (N i : ℕ) (f : X ⟶ Y) (Z : Braid) (h : i + (X.size + Z.size) ≤ N) :
    placed N i (f ▷ Z) = placed N (i + Z.size) f := by
  rw [← tensorHom_id, placed_tensor N i _ _ h, placed_id, mul_one]

/-- The structural exchange of two groups of parallel strands. -/
def exchange (X Y : Braid) : X ⊗ Y ≅ Y ⊗ X :=
  iso _ (block _ 0 X.size Y.size) ≪≫ eqToIso (Braid.ext (Nat.add_comm _ _))

theorem placed_exchange (N i : ℕ) (X Y : Braid) (h : i + (X.size + Y.size) ≤ N) :
    placed N i (exchange X Y).hom = block N i X.size Y.size := by
  rw [exchange, Iso.trans_hom, placed_comp, eqToIso.hom, placed_eqToHom, one_mul]
  exact insert_block (i := 0) h X.size Y.size (by omega)

theorem exchange_natural (f : W ⟶ X) (g : Y ⟶ Z) :
    (f ⊗ₘ g) ≫ (exchange X Z).hom = (exchange W Y).hom ≫ (g ⊗ₘ f) := by
  cases f; cases g
  apply ext_placed; intro N i hi
  rw [placed_comp, placed_comp, placed_exchange _ _ _ _ hi, placed_tensor _ _ _ _ hi,
    placed_tensor _ _ _ _ (by rw [size_tensor] at hi; omega)]
  exact block_natural (by rw [size_tensor] at hi; omega) _ _

instance braided : BraidedCategory Braid where
  braiding := exchange
  braiding_naturality_left f Z := by
    simpa only [id_tensorHom, tensorHom_id] using exchange_natural f (𝟙 Z)
  braiding_naturality_right X _ _ f := by
    simpa only [id_tensorHom, tensorHom_id] using exchange_natural (𝟙 X) f
  hexagon_forward X Y Z := by
    apply ext_placed; intro N i hi
    simp only [size_tensor] at hi
    simp (disch := (try simp only [size_tensor]); omega) only [placed_comp, placed_assoc,
      placed_whiskerLeft, placed_whiskerRight, placed_exchange, one_mul, mul_one, size_tensor]
    exact block_add_right _ _ _ _ _
  hexagon_reverse X Y Z := by
    apply ext_placed; intro N i hi
    simp only [size_tensor] at hi
    simp (disch := (try simp only [size_tensor]); omega) only [placed_comp, placed_assoc_inv,
      placed_whiskerLeft, placed_whiskerRight, placed_exchange, one_mul, mul_one, size_tensor]
    exact block_add_left _ _ _ _ _

/-- One free strand. -/
def strand : Braid := ⟨1⟩

/-- The elementary crossing really is the standard positive generator. -/
theorem crossing : (β_ strand strand).hom = Hom.of _ (generator 2 0) := by
  apply ext_placed; intro N i hi
  change i + (1 + 1) ≤ N at hi
  rw [show (β_ strand strand).hom = (exchange strand strand).hom from rfl,
    placed_exchange _ _ strand strand hi]
  change block N i 1 1 = ArtinBraid.insert N i 2 (generator 2 0)
  rw [block_single, insert_generator hi]
  rfl

end CatLib.Braid
