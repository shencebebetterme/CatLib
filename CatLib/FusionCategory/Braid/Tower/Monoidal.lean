/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:45:20 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Alignment
public import CatLib.FusionCategory.Braid.Tower.BlockUnit

/-! # Tensor recognition from local operators

The comparison of the two endomorphism towers respects both embeddings
of the first two levels. This suffices to recover a linear monoidal
equivalence when a full block has a matched unit summand and the
target contains a simple whose square covers every simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory FusionCenter TensorLink
open MonoidalLinear MonoidalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {X Y Z A B : C} {X' Y' Z' A' B' : D} [Simple X] [Simple X']
    {p : Parameters} {σ : Shape} {s : LocalRule p X σ} {t : LocalRule p X' σ}
    {n : ℕ}

namespace Strands

variable {a : Strands s t A A'}

theorem Coherent.left_three (w : a.Coherent)
    {g : A ⊗ A ⟶ A ⊗ A} {g' : A' ⊗ A' ⟶ A' ⊗ A'}
    (v : Matched s t (a.act a.point) (a.act a.point) g g') :
    Matched s t (a.act (a.act a.point)) (a.act (a.act a.point))
      (last A g) (last A' g') := by
  have h : Matched s t (a.join a).point (a.join a).point g g' := by
    simpa only [id_comp,comp_id] using (a.ungroup a).comp (v.comp (a.group a))
  exact (a.assoc_hom a a.point).comp
    ((Coherent.matches (a:=a.join a) (w.join w) h a.point).comp (a.assoc_inv a a.point))

variable {f g : A ⟶ A} {f' g' : A' ⟶ A'}

theorem Matches.cancel {z : ℂ} (nz : z ≠ 0)
    (h : a.Matches (f + z • g) (f' + z • g')) (k : a.Matches f f') : a.Matches g g' := by
  intro Z Z' P
  have v := Matches.smul (Matches.add (Matches.smul k (-1)) h) z⁻¹ P
  simpa only [neg_one_smul,neg_add_cancel_left,inv_smul_smul₀ nz] using v

theorem Matches.last {b : Strands s t Y Y'} (w : b.Coherent)
    {g : Y ⊗ Y ⟶ Y ⊗ Y} {g' : Y' ⊗ Y' ⟶ Y' ⊗ Y'}
    (h : (b.join b).Matches g g') :
    ((b.join b).join b).Matches (BraidTower.last Y g) (BraidTower.last Y' g') := by
  have v : Matched s t (b.act b.point) (b.act b.point) g g' := by
    simpa only [id_comp,comp_id] using (b.group b).comp (h.point.comp (b.ungroup b))
  have c : ((b.join b).join b).Coherent := Coherent.join (Coherent.join w w) w
  apply c.matches
  have e := ((b.join b).ungroup b).comp ((b.right (b.ungroup b)).comp
    ((w.left_three v).comp ((b.right (b.group b)).comp ((b.join b).group b))))
  simpa only [id_whiskerRight,id_comp,comp_id] using e

def tensorBlocks (l : s.Spans) (r : t.Spans) (w : a.Coherent)
    {u : Retract (𝟙_ C) A} {v : Retract (𝟙_ D) A'}
    (h : Matched s t a.point a.point (u.r ≫ u.i) (v.r ≫ v.i)) :
    TensorBlocks ℂ A A' :=
  let P := a.point
  let Q := a.act P
  let H := a.act Q
  { one := P.transfer l r
    two := Q.transfer l r
    three := H.transfer l r
    id₁ := P.transfer_id l r
    id₂ := Q.transfer_id l r
    id₃ := H.transfer_id l r
    comp₁ := P.transfer_comp l r
    comp₂ := Q.transfer_comp l r
    comp₃ := H.transfer_comp l r
    left₂ := fun _ => (Q.graph l r).mpr (w.matches ((P.graph l r).mp rfl) P)
    right₂ := fun _ => (Q.graph l r).mpr (a.right ((P.graph l r).mp rfl))
    left₃ := fun _ => (H.graph l r).mpr (w.left_three ((Q.graph l r).mp rfl))
    right₃ := fun _ => (H.graph l r).mpr (a.right ((Q.graph l r).mp rfl))
    unit := u
    unit' := v
    projection := (P.graph l r).mpr h }

theorem monoidal (l : s.Spans) (r : t.Spans) (w : a.Coherent)
    {u : Retract (𝟙_ C) A} {v : Retract (𝟙_ D) A'}
    (h : Matched s t a.point a.point (u.r ≫ u.i) (v.r ≫ v.i))
    (ca : Covers (tower X a.point.length)) (cb : Covers (tower X' a.point.length))
    {S : D} [Simple S] (cover : Covers (S ⊗ S)) :
    ∃ F : C ≌ D, F.functor.Linear ℂ ∧ Nonempty F.functor.Monoidal ∧
      Nonempty (F.functor.obj (tower X a.point.length) ≅ tower X' a.point.length) := by
  have c : Covers A := fun i => ⟨(ca i).some.trans a.point.left.retract⟩
  have d : Covers A' := fun i => ⟨(cb i).some.trans a.point.right.retract⟩
  let z := (SimpleClass.repOfIso S).symm.retract.trans (d (SimpleClass.of S)).some
  obtain ⟨F,lin,m,⟨i⟩⟩ := (tensorBlocks l r w (u:=u) (v:=v) h).monoidal c d z cover
  exact ⟨F,lin,m,⟨F.functor.mapIso a.point.left ≪≫ i ≪≫ a.point.right.symm⟩⟩

end Strands
end CatLib.BraidTower
