/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:14:34 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Casimir
public import CatLib.RepresentationTheory.OrientedBrauer.ExchangeSpectrum
public import CatLib.RepresentationTheory.OrientedBrauer.MatchingBasis

/-! # The exchange part of the Casimir operator

Move the strands of the external color to the front. The exchange part
is conjugate to the Jucys–Murphy operator for this prefix. The remaining
strand colors are immaterial.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory InvolutiveCrossing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 610000
variable {k : Type} [Field k] (t : k) (σ : Option k)
local notation "w" => word t σ
local notation "V" => strand t σ

private theorem pick_mem (x : Bool) (l : List Bool) (h : x ∈ l) :
    ∃ m, Nonempty (Insert x m l) := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,⟨.here _⟩⟩
    obtain ⟨m,⟨p⟩⟩ := ih h
    exact ⟨_,⟨.there y p⟩⟩

theorem push_iso {x : Bool} {m l : List Bool} (p : Insert x m l) : IsIso (p.push t σ) := by
  induction p with
  | here => rw [Insert.push]; infer_instance
  | there y p ih => rw [Insert.push,exchange]; infer_instance

private theorem no_exchange (x : Bool) (l : List Bool) (h : x ∉ l) :
    slotSum (crossSlot t σ x) l = 0 := by
  induction l with
  | nil => rw [slotSum]
  | cons y l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [slotSum,ih h.2]
    simp [crossSlot,h.1,SlotAction.zero,skipSlot]

theorem sorted_cross (x : Bool) (l : List Bool) :
    ∃ (Y : Word t σ) (n : ℕ) (e : power (tensorLeft (V x)) Y n ≅ w l),
      V x ◁ e.hom ≫ slotSum (crossSlot t σ x) l =
        exchangeSum (V x) Y n ≫ V x ◁ e.hom := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    by_cases h : x ∈ l
    · obtain ⟨m,⟨p⟩⟩ := pick_mem x l h
      obtain ⟨Y,n,e,q⟩ := ih m (show m.length < l.length by rw [p.length]; omega)
      have := push_iso t σ p
      let i := (tensorLeft (V x)).mapIso e ≪≫ asIso (p.push t σ)
      refine ⟨Y,n+1,i,?_⟩
      change V x ◁ (V x ◁ e.hom ≫ p.push t σ) ≫ _ =
        _ ≫ V x ◁ (V x ◁ e.hom ≫ p.push t σ)
      rw [whiskerLeft_comp,Category.assoc,slotSum_push,← Category.assoc,slotSum,exchangeSum_succ,
        Preadditive.comp_add,Preadditive.add_comp,crossSlot_self]
      dsimp only [SlotAction.swap]
      have aux := skipSlot_natural (X := V x) (V x) e.hom q
      erw [aux,exchange_natural]
      simp only [skipSlot,Category.assoc,Preadditive.add_comp]
    · exact ⟨w l,0,Iso.refl _,by rw [no_exchange t σ x l h,exchangeSum_zero]; simp⟩

variable {t σ} [CharZero k] [IsAlgClosed k]

theorem cross_eigenvalue (x : Bool) (l : List Bool) (z : k)
    (f : 𝟙_ (Word t σ) ⟶ w (x :: l)) (ne : f ≠ 0)
    (h : f ≫ slotSum (crossSlot t σ x) l = z • f) : ∃ a : ℤ, (a:k) = z := by
  obtain ⟨Y,n,e,q⟩ := sorted_cross t σ x l
  let i := (tensorLeft (V x)).mapIso e
  apply exchangeSum_eigenvalue (V x) Y _ n z (f ≫ i.inv)
  · intro zero
    exact ne (by erw [← Category.comp_id f,← i.inv_hom_id,← Category.assoc,zero]; simp)
  · apply (cancel_mono i.hom).mp
    change i.hom ≫ _ = _ ≫ i.hom at q
    erw [Category.assoc,Category.assoc,← q,i.inv_hom_id_assoc,h,Linear.smul_comp,
      Category.assoc,i.inv_hom_id,Category.comp_id]

end CatLib.OrientedBrauer
