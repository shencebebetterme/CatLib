/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:21:24 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Spectral
public import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # Endomorphism blocks at the last step of a tensor power -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalPreadditive

variable {R : (Y ⊗ X ⟶ Y ⊗ X) → Prop}
    {i j k l : SimpleClass C}

def Occurs (Y : C) (i : SimpleClass C) : Prop := Nonempty (Retract i.rep Y)

def Edge (X : C) (j i : SimpleClass C) : Prop := Occurs (j.rep ⊗ X) i

theorem occurs_iff : Occurs Y i ↔ 0 < Module.finrank ℂ (i.rep ⟶ Y) := by
  rw [Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨r⟩
    exact ⟨r.i,fun z => id_nonzero _ (by rw [← r.retract,z,zero_comp])⟩
  rintro ⟨f,h⟩
  obtain ⟨g,e⟩ := (IsMultifusionCategory.semisimple (k:=ℂ) Y).simple_map_retract h
  exact ⟨⟨f,g,e⟩⟩

theorem occurs_of_in {f : i.rep ⟶ Y} (n : f ≠ 0) : Occurs Y i :=
  occurs_iff.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,n⟩)

theorem occurs_of_out {f : Y ⟶ i.rep} (n : f ≠ 0) : Occurs Y i := by
  rw [occurs_iff,simple_hom_finrank_swap]
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,n⟩

/-- The whole block from the penultimate label j to k, with final label i. -/
def Corner (R : (Y ⊗ X ⟶ Y ⊗ X) → Prop) (i j k : SimpleClass C) : Prop :=
  ∀ (p : Y ⟶ j.rep) (f : j.rep ⊗ X ⟶ i.rep) (g : i.rep ⟶ k.rep ⊗ X)
    (q : k.rep ⟶ Y), R (p ▷ X ≫ f ≫ g ≫ q ▷ X)

theorem diagonal_local [BraidedCategory C] {r : RibbonStructure C}
    (h : Closed R) (tw : R (r.θ.hom.app (Y ⊗ X)))
    (sep : ∀ k, Edge X j k → twistScalar ℂ r k = twistScalar ℂ r i → k = i)
    (prev : ∀ p : Y ⟶ Y, R (p ▷ X))
    (m : fusionMultiplicity ℂ j.rep X i.rep ≤ 1) : Corner R i j j := by
  intro p f g q
  obtain ⟨e,he,proj⟩ := spectral_fibre h tw i
  have localize (k : L) (u : k.rep ⟶ j.rep ⊗ X) :
      u ≫ q ▷ X ≫ e = if k = i then u ≫ q ▷ X else 0 := by
    rw [← assoc,proj]
    by_cases n : u = 0
    · simp [n]
    have iff : twistScalar ℂ r k = twistScalar ℂ r i ↔ k = i :=
      ⟨sep k (occurs_of_in n),congrArg _⟩
    simp only [iff]
  obtain ⟨c,a⟩ := channel_on m (p ▷ X) (q ▷ X) f g e localize
  rw [a,← assoc,← comp_whiskerRight]
  exact h.smul _ (h.comp (prev _) he)

theorem diagonal [BraidedCategory C] {r : RibbonStructure C}
    (h : Closed R) (tw : R (r.θ.hom.app (Y ⊗ X)))
    (sep : Function.Injective (twistScalar ℂ r))
    (prev : ∀ p : Y ⟶ Y, R (p ▷ X))
    (m : fusionMultiplicity ℂ j.rep X i.rep ≤ 1) : Corner R i j j :=
  diagonal_local h tw (fun _ _ => @sep _ _) prev m

theorem Corner.trans (a : Corner R i j k) (b : Corner R i k l)
    (h : Closed R) (s : Occurs Y k) (e : Edge X k i) : Corner R i j l := by
  obtain ⟨v⟩ := s
  obtain ⟨w⟩ := e
  intro p f g q
  have c := h.comp (a p f w.i v.i) (b v.r w.r g q)
  simpa only [assoc,← comp_whiskerRight_assoc,v.retract,id_whiskerRight,id_comp,w.retract_assoc]
    using c

theorem full_of_corners (h : Closed R)
    (step : ∀ (i : L) (p : Y ⊗ X ⟶ i.rep) (q : i.rep ⟶ Y ⊗ X), R (p ≫ q) ∨
      ∀ j k, Occurs Y j → Occurs Y k → Edge X j i → Edge X k i → Corner R i j k)
    (f : Y ⊗ X ⟶ Y ⊗ X) : R f := by
  obtain ⟨U⟩ := Semisimple.AlgebraicFrame.nonempty (k:=ℂ)
    (IsMultifusionCategory.semisimple (k:=ℂ) (Y ⊗ X))
  obtain ⟨V⟩ := Semisimple.AlgebraicFrame.nonempty (k:=ℂ)
    (IsMultifusionCategory.semisimple (k:=ℂ) Y)
  rw [← id_comp f,← U.total,Preadditive.sum_comp]
  apply h.sum
  intro s
  rw [assoc]
  rcases step _ (U.π s) (U.ι s ≫ f) with ok|all
  · exact ok
  let p := U.π s
  let q := U.ι s ≫ f
  have split : (∑ j, V.π j ▷ X ≫ V.ι j ▷ X) = 𝟙 (Y ⊗ X) := by
    simp only [← comp_whiskerRight,← sum_whiskerRight,V.total,id_whiskerRight]
  change R (p ≫ q)
  rw [← id_comp p,← comp_id q,← split,Preadditive.sum_comp,Preadditive.sum_comp]
  apply h.sum
  intro j
  rw [Preadditive.comp_sum,Preadditive.comp_sum]
  apply h.sum
  intro k
  simp only [assoc]
  by_cases a : V.π j = 0
  · simpa [a] using h.zero
  by_cases b : V.ι k = 0
  · simpa [b] using h.zero
  by_cases c : V.ι j ▷ X ≫ p = 0
  · rw [reassoc_of% c,zero_comp,comp_zero]; exact h.zero
  by_cases d : q ≫ V.π k ▷ X = 0
  · rw [reassoc_of% d,zero_comp,comp_zero,comp_zero,comp_zero]; exact h.zero
  simpa only [assoc] using all _ _ (occurs_of_out a) (occurs_of_in b) (occurs_of_out c)
    (occurs_of_in d) (V.π j) (V.ι j ▷ X ≫ p) (q ≫ V.π k ▷ X) (V.ι k)

end CatLib.BraidTower
