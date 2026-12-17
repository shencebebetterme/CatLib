/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:19:13 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Straightening

/-! # Removing the first strand of a shuffle

Slide its insertion through every elementary interchange. The remaining
strands still form a shuffle, and the endpoint of the removed strand
determines which insertion is needed at the end.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
variable {k : Type*} [CommRing k] {t : k} {σ : Option k}
local notation "w" => word t σ
local notation "V" => strand t σ
variable {l m n : List Bool}

variable (t) in
theorem Gate.slide_push (g : Gate σ m n) (len : m.length = n.length)
    {x : Bool} (p : Insert x l m) :
    ∃ (r : List Bool) (q : Insert x r n) (f : w l ⟶ w r),
      Shuffle f ∧ p.push t σ ≫ g.run t = V x ◁ f ≫ q.push t σ := by
  induction g generalizing l with
  | stay => exact ⟨l,p,_,.id l,by rw [run,whiskerLeft_id,Category.id_comp,Category.comp_id]⟩
  | cup | cap => simp at len; omega
  | swap y z u =>
    cases p with
    | here =>
      exact ⟨_,.there z (.here _),_,.id _,by
        rw [run,Insert.push,Insert.push,Insert.push,whiskerLeft_id,whiskerLeft_id,
          Category.id_comp,Category.id_comp,Category.comp_id]⟩
    | there _ p =>
      cases p with
      | here =>
        exact ⟨_,.here _,_,.id _,by
          rw [run,Insert.push,Insert.push,Insert.push,whiskerLeft_id,whiskerLeft_id,
            Category.comp_id,exchange_cancel,Category.id_comp]
          rfl⟩
      | @there _ a b p =>
        refine ⟨_,.there z (.there y p),_,.step (.swap y z a) rfl,?_⟩
        simp only [run,Insert.push,word,whiskerLeft_comp,Category.assoc]
        rw [exchange_natural,exchange_braid_assoc]
  | under y g ih =>
    cases p with
    | here =>
      refine ⟨_,.here _,_,.step g (Nat.succ.inj len),?_⟩
      rw [Insert.push,Insert.push,run,Category.id_comp,Category.comp_id]
    | there _ p =>
      obtain ⟨r,q,f,h,e⟩ := ih (Nat.succ.inj len) p
      refine ⟨_,.there y q,_,h.under y,?_⟩
      rw [Insert.push,Insert.push,run,Category.assoc,← whiskerLeft_comp,e,whiskerLeft_comp,
        exchange_natural_assoc]

theorem Shuffle.slide_push {g : w m ⟶ w n} (h : Shuffle g)
    {x : Bool} (p : Insert x l m) :
    ∃ (r : List Bool) (q : Insert x r n) (f : w l ⟶ w r),
      Shuffle f ∧ p.push t σ ≫ g = V x ◁ f ≫ q.push t σ := by
  induction h generalizing l with
  | id => exact ⟨l,p,_,.id l,by rw [whiskerLeft_id,Category.id_comp,Category.comp_id]⟩
  | step g len => exact g.slide_push t len p
  | comp _ _ i j =>
    obtain ⟨r,q,f,h,e⟩ := i p
    obtain ⟨s,u,g,b,d⟩ := j q
    exact ⟨_,u,_,h.comp b,by rw [← Category.assoc,e,Category.assoc,d,whiskerLeft_comp,
      Category.assoc]⟩

theorem Shuffle.isIso {g : w m ⟶ w n} (h : Shuffle g) : IsIso g := by
  induction h with
  | id => infer_instance
  | comp => infer_instance
  | step g len =>
    induction g with
    | stay => rw [Gate.run]; infer_instance
    | swap => rw [Gate.run,exchange]; infer_instance
    | cup | cap => simp at len; omega
    | under y g ih =>
      have := ih (Nat.succ.inj len)
      rw [Gate.run]
      infer_instance

end CatLib.OrientedBrauer
