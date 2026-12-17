/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:56:32 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.YoungPiece

/-! # Pairing objects by dimensions of morphism spaces -/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
variable {k : Type} [Field k] {t : k} {A B V W : DeligneRep t}

def pairing (V W : DeligneRep t) : k := Module.finrank k (V ⟶ W)

theorem pairing_iso (e : A ≅ V) (f : B ≅ W) : pairing A B = pairing V W :=
  congrArg Nat.cast (Linear.homCongr k e f).finrank_eq

theorem pairing_zero (h : ∀ f : V ⟶ W, f = 0) : pairing V W = 0 := by
  rw [pairing, Module.finrank_zero_iff.mpr ((subsingleton_iff_forall_eq (0 : V ⟶ W)).mpr h), Nat.cast_zero]

theorem pairing_retract (a : Retract V A) (b : Retract W B) :
    pairing V W = LinearMap.trace k _ (act k (a.r ≫ a.i) (b.r ≫ b.i)) := by
  let i := Linear.leftComp k B a.r ∘ₗ Linear.rightComp k V b.i
  let j := Linear.leftComp k W a.i ∘ₗ Linear.rightComp k A b.r
  have l : j ∘ₗ i = LinearMap.id := by
    apply LinearMap.ext
    intro f
    change a.i ≫ (a.r ≫ f ≫ b.i) ≫ b.r = f
    rw [Category.assoc, Category.assoc, a.retract_assoc, b.retract, Category.comp_id]
  have r : i ∘ₗ j = act k (a.r ≫ a.i) (b.r ≫ b.i) := by
    apply LinearMap.ext
    intro f
    change a.r ≫ (a.i ≫ f ≫ b.r) ≫ b.i = (a.r ≫ a.i) ≫ f ≫ b.r ≫ b.i
    simp only [Category.assoc]
  rw [← r, ← LinearMap.trace_comp_comm' i j, l, LinearMap.trace_id, pairing]

theorem pairing_split (a : Retract A V) (b : Retract B V)
    (e : a.r ≫ a.i + b.r ≫ b.i = 𝟙 V) :
    pairing V W = pairing A W + pairing B W := by
  rw [pairing_retract a (Retract.refl W), pairing_retract b (Retract.refl W),
    ← map_add]
  have l : act k (a.r ≫ a.i) ((Retract.refl W).r ≫ (Retract.refl W).i) +
      act k (b.r ≫ b.i) ((Retract.refl W).r ≫ (Retract.refl W).i) = LinearMap.id := by
    apply LinearMap.ext
    intro f
    change (a.r ≫ a.i) ≫ f ≫ 𝟙 W ≫ 𝟙 W + (b.r ≫ b.i) ≫ f ≫ 𝟙 W ≫ 𝟙 W = f
    rw [← Preadditive.add_comp,e,Category.id_comp,Category.comp_id,Category.comp_id]
  rw [l, LinearMap.trace_id, pairing]

theorem pairing_split_right (a : Retract A V) (b : Retract B V)
    (e : a.r ≫ a.i + b.r ≫ b.i = 𝟙 V) :
    pairing W V = pairing W A + pairing W B := by
  rw [pairing_retract (Retract.refl W) a, pairing_retract (Retract.refl W) b, ← map_add]
  have l : act k ((Retract.refl W).r ≫ (Retract.refl W).i) (a.r ≫ a.i) +
      act k ((Retract.refl W).r ≫ (Retract.refl W).i) (b.r ≫ b.i) = LinearMap.id := by
    apply LinearMap.ext
    intro f
    change (𝟙 W ≫ 𝟙 W) ≫ f ≫ a.r ≫ a.i + (𝟙 W ≫ 𝟙 W) ≫ f ≫ b.r ≫ b.i = f
    rw [← Preadditive.comp_add,← Preadditive.comp_add,e,Category.comp_id,
      Category.id_comp,Category.comp_id]
  rw [l, LinearMap.trace_id, pairing]

theorem split_rows (e : V ≅ A ⊞ B) :
    ∃ (a : Retract A V) (b : Retract B V), a.r ≫ a.i + b.r ≫ b.i = 𝟙 V := by
  refine ⟨⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩,
    ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩,?_⟩
  change (e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv +
    (e.hom ≫ biprod.snd) ≫ biprod.inr ≫ e.inv = _
  rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc,
    ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total]
  simp

variable [CharZero k] (t u : k) {r s : ℕ}

theorem pairing_piece (p : Nat.Partition r) (q : Nat.Partition s) :
    pairing (piece t p) (piece t q) = pairing (piece u p) (piece u q) := by
  let a := Specht.projector k p
  let b := Specht.projector k q
  have at_param (v : k) : pairing (piece v p) (piece v q) =
      LinearMap.trace k _ (act k (X := standard v r) (Y := standard v s)
        (permVector v a) (permVector v b)) := by
    rw [pairing_retract (pieceRetract v p) (pieceRetract v q), piece_projector, piece_projector]
    exact trace_on_rows (X := standard v r) (Y := standard v s)
      (permVector v a) (permVector v b)
  rw [at_param,at_param]
  apply congrArg (LinearMap.trace k (Diagrams k (Fin r) (Fin s)))
  apply LinearMap.ext
  intro f
  change glue t (permVector t a) (glue t f (permVector t b)) =
    glue u (permVector u a) (glue u f (permVector u b))
  erw [perm_left t u,perm_right t u]
  rfl

end CatLib.PartitionDiagram
