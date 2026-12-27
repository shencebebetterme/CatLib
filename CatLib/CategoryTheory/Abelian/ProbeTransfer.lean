/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:45:45 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BilinearProbe

/-! # Changing the coordinates of a universal family -/

@[expose] public section
noncomputable section
namespace CatLib.IsRightExactProbe
open CategoryTheory Category Functor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe v u
variable {k : Type*} [Field k] {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]
    {I J : Type*} [Category* I] [Category* J] {R : I ⥤ M} {R' : J ⥤ M}
    {W : RightExactLinearFunctor k M M} {e : R ⟶ R ⋙ W.obj} {e' : R' ⟶ R' ⋙ W.obj}

/-- Reindex a probe by an equivalence and a natural identification of the families. -/
theorem transfer (h : IsRightExactProbe.{v,u} R W e)
    (F : J ⥤ I) [F.IsEquivalence] (p : R' ≅ F ⋙ R)
    (hp : ∀ j, p.hom.app j ≫ e.app (F.obj j) = e'.app j ≫ W.obj.map (p.hom.app j)) :
    IsRightExactProbe.{v,u} R' W e' := by
  intro N _ _ _ S G t
  let V := (whiskeringLeft J I N).obj F
  let t' : V.obj (R ⋙ S.obj) ⟶ V.obj (R ⋙ G.obj) :=
    whiskerRight p.inv S.obj ≫ t ≫ whiskerRight p.hom G.obj
  obtain ⟨a, ha⟩ := V.map_surjective t'
  have cond (b : W.obj ⋙ S.obj ⟶ G.obj) :
      (∀ i, S.obj.map (e.app i) ≫ b.app (R.obj i) = a.app i) ↔
      (∀ j, S.obj.map (e'.app j) ≫ b.app (R'.obj j) = t.app j) := by
    let v : R ⋙ S.obj ⟶ R ⋙ G.obj := whiskerRight e S.obj ≫ whiskerLeft R b
    have z : (∀ i, S.obj.map (e.app i) ≫ b.app (R.obj i) = a.app i) ↔ v = a :=
      ⟨fun q => NatTrans.ext (funext q), fun q => fun i => NatTrans.congr_app q i⟩
    rw [z, ← V.map_injective.eq_iff, ha]
    have w (j : J) : (V.map v).app j = t'.app j ↔
        S.obj.map (e'.app j) ≫ b.app (R'.obj j) = t.app j := by
      change S.obj.map (e.app (F.obj j)) ≫ b.app (R.obj (F.obj j)) =
        S.obj.map (p.inv.app j) ≫ t.app j ≫ G.obj.map (p.hom.app j) ↔ _
      rw [← cancel_epi (S.obj.map (p.hom.app j)), ← S.obj.map_comp_assoc, hp,
        ← S.obj.map_comp_assoc, Iso.hom_inv_id_app, S.obj.map_comp, assoc,
        S.obj.map_id, id_comp]
      have n : S.obj.map (W.obj.map (p.hom.app j)) ≫ b.app (R.obj (F.obj j)) =
          b.app (R'.obj j) ≫ G.obj.map (p.hom.app j) := b.naturality _
      rw [n, ← assoc, cancel_mono]
    exact ⟨fun q j => (w j).mp (NatTrans.congr_app q j),
      fun q => NatTrans.ext (funext fun j => (w j).mpr (q j))⟩
  exact (existsUnique_congr cond).mp (h S G a)

end CatLib.IsRightExactProbe
