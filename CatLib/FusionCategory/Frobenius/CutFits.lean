/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:41:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutTransition

/-! # Comparison bases for all remaining words

The outer context is chosen before any of the remaining words.
Each comparison basis may depend on the word and the simple label.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut
open CategoryTheory MonoidalCategory Limits Module
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {c : TensorCut C} {A B D E X Y : C} {j : SimpleClass C}
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}

structure Fits (a : t.Context c.F) (b : Pair k c X Y j) : Prop where
  actual : ∀ x, coordSupNorm (realAbv w) b.fst x = a.size (X ⊗ Y) j x
  width : b.Width (realAbv w) (t.K ^ 18)
  split : c.Split X Y j (realAbv w) b

def restrict (a : t.Context (c.surround D E).F) (f : A ⟶ D) (g : B ⟶ E)
    [IsSplitMono f] [IsSplitMono g] : t.Context (c.surround A B).F :=
  a.restrict (c.sides f g) (fun Z => by let := c.sides_mono f g Z; infer_instance)

theorem Fits.restrict {a : t.Context (c.surround D E).F}
    {b : Pair k (c.surround D E) X Y j} (h : Fits a b)
    (f : A ⟶ D) (g : B ⟶ E) [IsSplitMono f] [IsSplitMono g] :
    ∃ d : Pair k (c.surround A B) X Y j, Fits (TensorCut.restrict (c := c) a f g) d ∧
      b.Restricts (realAbv w) d (c.move (k := k) X Y j f g) := by
  obtain ⟨d, hd⟩ := b.exists_restriction _ (realAbv_nonarchimedean t.norm_nonarchimedean)
    _ (c.move_injective (k := k) X Y j f g)
  exact ⟨d, ⟨fun x => (hd.1 x).trans (h.actual _), hd.width h.width, fun {H} i _ => Split.restrict (f := f) (g := g) h.split hd i⟩, hd⟩

theorem quotient (a : t.Context (c.surround A B).F)
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    (f : A ⟶ D) (g : B ⟶ E) [IsSplitEpi f] [IsSplitEpi g] :
    ∃ a' : t.Context (c.surround D E).F,
      ∀ {X Y}, Word X → Word Y → ∀ {j} (b : Pair k (c.surround A B) X Y j), Fits a b →
        ∃ d : Pair k (c.surround D E) X Y j, Fits a' d ∧
          b.Projects (realAbv w) d (c.move (k := k) X Y j f g) := by
  obtain ⟨a', ha⟩ := a.quotient hc hr (c.sides f g) (c.sides_epi f g)
  refine ⟨a', ?_⟩
  intro X Y hx hy j b h
  obtain ⟨d, hd⟩ := b.exists_projection _ (realAbv_nonarchimedean t.norm_nonarchimedean)
    _ (c.move_surjective (k := k) X Y j f g)
  obtain ⟨hm, hl⟩ := ha _ (s.tensor hx hy) j
  refine ⟨d, ⟨hd.agree ?_ ?_, hd.width h.width, fun {H} i _ => Split.project (f := f) (g := g) h.split hd i⟩, hd⟩
  · intro x
    rw [h.actual]
    exact hm _
  · intro y
    obtain ⟨x, he, hle⟩ := hl y
    exact ⟨x, he, (h.actual x).le.trans hle.le⟩

def inner (a : t.Context c.F) (hx : Word A) (hy : Word B) :
    t.Context (c.surround A B).F :=
  a.precompose (tensorRight B ⋙ tensorLeft A) (fun h => s.tensor hx (s.tensor h hy)) (by
    intro U V hu hv f
    change t.norm.size (A ◁ (f ▷ B)) ≤ t.norm.size f
    rw [← id_tensorHom, ← tensorHom_id]
    rw [t.norm.tensor_eq hx hx (s.tensor hu hy) (s.tensor hv hy), t.norm.tensor_eq hu hv hy hy]
    exact (mul_le_of_le_one_left bot_le (t.norm_good (s.id hx))).trans
      (mul_le_of_le_one_right bot_le (t.norm_good (s.id hy))))


theorem Fits.regroup {a : t.Context c.F} {b : Pair k c (A ⊗ X) (Y ⊗ B) j}
    (h : Fits a b) (ha : Word A) (hb : Word B) (hx : Word X) (hy : Word Y) (l : ℝ) :
    ∃ d : Pair k (c.surround A B) X Y j, Fits (inner (c := c) a ha hb) d ∧
      d.cost (realAbv w) l = b.cost (realAbv w) l := by
  let e := TensorCut.regroup (k := k) A B X Y
  let r := c.F.mapIso e
  let i := Linear.rightComp k j.rep r.hom
  have hi : Function.Injective i := fun _ _ he => (cancel_mono r.hom).mp he
  obtain ⟨d, hd⟩ := b.exists_restriction _ (realAbv_nonarchimedean t.norm_nonarchimedean) i hi
  have hs : Function.Surjective i := fun x => ⟨x ≫ r.inv, by simp [i]⟩
  refine ⟨d, ⟨?_, hd.width h.width, ?_⟩,
    hd.equiv (realAbv_nonarchimedean t.norm_nonarchimedean) l (LinearEquiv.ofBijective i ⟨hi,hs⟩)⟩
  · intro x
    rw [hd.1, h.actual]
    have he : s.good e.hom ∧ s.good e.inv := by
      simp only [e, TensorCut.regroup, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
        whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, ← id_tensorHom]
      exact ⟨s.comp (s.prod (s.id ha) (s.assoc hx hy hb).1) (s.assoc ha hx (s.tensor hy hb)).2,
        s.comp (s.assoc ha hx (s.tensor hy hb)).1 (s.prod (s.id ha) (s.assoc hx hy hb).2)⟩
    have hu := s.tensor ha (s.tensor (s.tensor hx hy) hb)
    have hv := s.tensor (s.tensor ha hx) (s.tensor hy hb)
    apply le_antisymm
    · exact (a.bound hu hv e.hom j x).trans (mul_le_of_le_one_right bot_le (t.norm_good he.1))
    · have hl := (a.bound hv hu e.inv j (i x)).trans
        (mul_le_of_le_one_right bot_le (t.norm_good he.2))
      change a.size _ j ((x ≫ r.hom) ≫ r.inv) ≤ _ at hl
      erw [Category.assoc, r.hom_inv_id, Category.comp_id] at hl
      exact hl
  · unfold Split
    have hn (z : j.rep ⟶ c.L.obj (A ⊗ X) ⊗ c.R.obj (Y ⊗ B)) :
        coordSupNorm (realAbv w) d.snd (z ≫ ((c.surround A B).iso X Y).inv) =
          coordSupNorm (realAbv w) b.snd (z ≫ (c.iso (A ⊗ X) (Y ⊗ B)).inv) := by
      rw [hd.2]
      change coordSupNorm _ _ ((z ≫ _ ≫ r.inv) ≫ r.hom) = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    intro H f hf
    obtain ⟨z,hz,hle⟩ := h.split f
    exact ⟨z,hz,fun x => (hn _).le.trans ((hle x).trans (hn x).ge)⟩

end CatLib.Frobenius.TensorCut
