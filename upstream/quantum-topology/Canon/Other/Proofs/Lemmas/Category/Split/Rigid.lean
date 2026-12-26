/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Category.Fusion.VecG
public import Canon.Other.Proofs.Lemmas.Category.GradedVect.Mat
public import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
public import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Pairing
public import Canon.Other.Proofs.Lemmas.Category.TensorEquivalence
public import Mathlib.CategoryTheory.NatIso

@[expose] public section
/-! # Duals and twists in split categories -/

open CategoryTheory MonoidalCategory ExactPairing Limits

noncomputable section

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {ι : Type*} [Fintype ι] {X Y : C} {S T : ι → C}

section Split

variable {k : Type w} [Field k] [Linear k C] [HasFiniteBiproducts C] {L : Type} {s : L → C}

omit [MonoidalCategory C] [MonoidalPreadditive C] [HasFiniteBiproducts C] in
/-- A linear equivalence carries a splitting family to a splitting family. -/
theorem IsSplittingFamily.map_of_isEquivalence (hs : IsSplittingFamily k s) {D : Type*}
    [Category* D] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k]
    [F.IsEquivalence] : IsSplittingFamily k fun x => F.obj (s x) where
  eq_zero i j hij f := by
    obtain ⟨g, rfl⟩ := F.map_surjective f
    simp [hs.eq_zero i j hij g]
  exists_smul i f := by
    obtain ⟨g, rfl⟩ := F.map_surjective f
    obtain ⟨c, rfl⟩ := hs.exists_smul i g
    exact ⟨c, by simp⟩
  id_ne_zero i h := hs.id_ne_zero i (F.map_injective (by simp [h]))
  id_mem_span Y := by
    refine id_mem_span_of_retract (F.objObjPreimageIso Y).inv (F.objObjPreimageIso Y).hom
      (Iso.inv_hom_id _) ?_
    exact id_mem_span_map F s (X := F.objPreimage Y) ⊥ (by simp)
      (by simpa using hs.id_mem_span (F.objPreimage Y))

end Split

end Canon

end
