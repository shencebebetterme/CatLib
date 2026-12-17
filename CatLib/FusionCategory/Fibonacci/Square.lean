/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:46:31 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Travel

/-! # Recoupling on a square of Fibonacci strings

The initial increasing square determines every interchange in the orbit.
Crossing a descending edge inverts the coefficient. Crossing a loop
cancels the factor against its inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

variable {X Y m n p q : C}

namespace Slide

section Left
variable {l : Left X m n} {s : Left X p q} {r : Edge (m ⊗ Y) p}
  {t : Edge (n ⊗ Y) q} {k : ℂˣ}

private theorem move_left (f : p ⟶ (X ⊗ m) ⊗ Y) (g : X ⊗ m ⟶ n) :
    X ◁ (f ≫ g ▷ Y) ≫ (α_ X n Y).inv =
      X ◁ f ≫ (α_ X (X ⊗ m) Y).inv ≫ (X ◁ g) ▷ Y := by monoidal

private theorem descend (h : Slide l.up r s.up t k) :
    X ◁ s.e.inv ≫ X ◁ t.i ≫ (α_ X n Y).inv =
      (↑(k⁻¹) : ℂ) • (X ◁ (X ◁ r.i ≫ (α_ X m Y).inv) ≫
        (α_ X (X ⊗ m) Y).inv ≫ (X ◁ l.e.inv) ▷ Y) := by
  have e : s.e.inv ≫ t.i = (↑(k⁻¹) : ℂ) • ((X ◁ r.i ≫ (α_ X m Y).inv) ≫ l.e.inv ▷ Y) := by
    have e := s.e.inv ≫= h.rev =≫ l.e.inv ▷ Y
    simpa only [viaL,viaR,Left.up,Category.assoc,← comp_whiskerRight,l.e.hom_inv_id,
      id_whiskerRight,Category.comp_id,Linear.smul_comp,Linear.comp_smul,Iso.inv_hom_id_assoc]
      using e
  rw [← whiskerLeft_comp_assoc,e,MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,move_left]

theorem descend_cup (c : 𝟙_ C ⟶ X ⊗ X) (f : p ⟶ m ⊗ Y) :
    (λ_ p).inv ≫ c ▷ p ≫ (α_ X X p).hom ≫ X ◁ (X ◁ f ≫ (α_ X m Y).inv) ≫
      (α_ X (X ⊗ m) Y).inv =
      f ≫ ((λ_ m).inv ≫ c ▷ m ≫ (α_ X X m).hom) ▷ Y := by
  rw [whiskerLeft_comp,Category.assoc,← associator_naturality_right_assoc,← whisker_exchange_assoc]
  monoidal

theorem descend_tr (c : X ⟶ X ⊗ X) (f : p ⟶ m ⊗ Y) :
    c ▷ p ≫ (α_ X X p).hom ≫ X ◁ (X ◁ f ≫ (α_ X m Y).inv) ≫
      (α_ X (X ⊗ m) Y).inv =
      X ◁ f ≫ (α_ X m Y).inv ≫ (c ▷ m ≫ (α_ X X m).hom) ▷ Y := by
  rw [whiskerLeft_comp,Category.assoc,← associator_naturality_right_assoc,← whisker_exchange_assoc]
  monoidal

theorem downL (h : Slide l.up r s.up t k) (d : s.localData = l.localData) :
    Slide l.down t s.down r (k⁻¹) := by
  simp only [Slide,viaR,viaL,Left.down,Category.assoc]
  rw [descend h,d]
  simp only [Linear.comp_smul]
  rw [reassoc_of% (descend_cup l.localData.cup r.i)]
  simp only [comp_whiskerRight,Category.assoc]

theorem loopL (h : Slide l.up r s.up t k) (d : s.localData = l.localData) :
    Slide l.loop t s.loop t 1 := by
  simp only [Slide,viaR,viaL,Left.loop,Category.assoc,Units.val_one,one_smul]
  rw [descend h,d]
  simp only [Linear.comp_smul]
  rw [reassoc_of% (descend_tr l.localData.tr r.i)]
  have a : s.e.hom ≫ X ◁ r.i ≫ (α_ X m Y).inv = (k : ℂ) • (t.i ≫ l.e.hom ▷ Y) := h
  rw [reassoc_of% a,Linear.smul_comp,smul_smul,Units.inv_mul,one_smul]
  simp only [comp_whiskerRight,Category.assoc]

end Left

section Right

variable {r : Right Y m p} {t : Right Y n q} {l : Edge (X ⊗ m) n}
  {s : Edge (X ⊗ p) q} {k : ℂˣ}

private theorem move_right (f : n ⟶ X ⊗ (m ⊗ Y)) (g : m ⊗ Y ⟶ p) :
    (f ≫ X ◁ g) ▷ Y ≫ (α_ X p Y).hom =
      f ▷ Y ≫ (α_ X (m ⊗ Y) Y).hom ≫ X ◁ (g ▷ Y) := by monoidal

private theorem descendR (h : Slide l r.up s t.up k) :
    t.e.inv ▷ Y ≫ s.i ▷ Y ≫ (α_ X p Y).hom =
      (k : ℂ) • ((l.i ▷ Y ≫ (α_ X m Y).hom) ▷ Y ≫
        (α_ X (m ⊗ Y) Y).hom ≫ X ◁ (r.e.inv ▷ Y)) := by
  have e : t.e.inv ≫ s.i = (k : ℂ) • ((l.i ▷ Y ≫ (α_ X m Y).hom) ≫ X ◁ r.e.inv) := by
    have e := t.e.inv ≫= h =≫ (α_ X m Y).hom ≫ X ◁ r.e.inv
    simpa only [viaL,viaR,Right.up,Category.assoc,← whiskerLeft_comp,r.e.hom_inv_id,
      whiskerLeft_id,Category.comp_id,Linear.smul_comp,Linear.comp_smul,Iso.inv_hom_id_assoc]
      using e
  rw [← comp_whiskerRight_assoc,e,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,move_right]

theorem descendR_cup (c : 𝟙_ C ⟶ Y ⊗ Y) (f : n ⟶ X ⊗ m) :
    (ρ_ n).inv ≫ n ◁ c ≫ (α_ n Y Y).inv ≫ (f ▷ Y ≫ (α_ X m Y).hom) ▷ Y ≫
      (α_ X (m ⊗ Y) Y).hom =
      f ≫ X ◁ ((ρ_ m).inv ≫ m ◁ c ≫ (α_ m Y Y).inv) := by
  rw [comp_whiskerRight,Category.assoc,← associator_inv_naturality_left_assoc,whisker_exchange_assoc]
  monoidal

theorem descendR_tr (c : Y ⟶ Y ⊗ Y) (f : n ⟶ X ⊗ m) :
    n ◁ c ≫ (α_ n Y Y).inv ≫ (f ▷ Y ≫ (α_ X m Y).hom) ▷ Y ≫
      (α_ X (m ⊗ Y) Y).hom =
      f ▷ Y ≫ (α_ X m Y).hom ≫ X ◁ (m ◁ c ≫ (α_ m Y Y).inv) := by
  rw [comp_whiskerRight,Category.assoc,← associator_inv_naturality_left_assoc,whisker_exchange_assoc]
  monoidal

theorem downR (h : Slide l r.up s t.up k) (d : t.localData = r.localData) :
    Slide s r.down l t.down (k⁻¹) := by
  rw [opposite]
  simp only [Right.down,Category.assoc,inv_inv]
  rw [descendR h,d]
  simp only [Linear.comp_smul]
  rw [reassoc_of% (descendR_cup r.localData.cup l.i)]
  simp only [whiskerLeft_comp,Category.assoc]

theorem loopR (h : Slide l r.up s t.up k) (d : t.localData = r.localData) :
    Slide s r.loop s t.loop 1 := by
  rw [opposite]
  simp only [Right.loop,Category.assoc,inv_one,Units.val_one,one_smul]
  rw [descendR h,d]
  simp only [Linear.comp_smul]
  rw [reassoc_of% (descendR_tr r.localData.tr l.i)]
  have a : t.e.hom ≫ l.i ▷ Y ≫ (α_ X m Y).hom =
      (↑(k⁻¹) : ℂ) • (s.i ≫ X ◁ r.e.hom) := opposite.mp h
  rw [reassoc_of% a,Linear.smul_comp,smul_smul,Units.mul_inv,one_smul]
  simp only [whiskerLeft_comp,Category.assoc]

end Right

end Slide


/-- A scalar comparison exists whenever the left path is an isomorphism
and the endpoint is simple. -/
theorem first_slide (l : Left X m n) (r : Edge (m ⊗ Y) p)
    (s : Edge (X ⊗ p) q) (t : Right Y n q) [Simple q] :
    ∃ k : ℂˣ, Slide l.up r s t.up k := by
  let e := t.e ≪≫ l.e ▷ᵢ Y
  obtain ⟨k,hk⟩ := endomorphism_simple_eq_smul_id ℂ (viaR r s ≫ e.inv)
  have a : viaR r s = k • e.hom := by
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Linear.smul_comp,Category.id_comp]
      using hk.symm =≫ e.hom
  have ne : k ≠ 0 := by
    intro eq
    have h := viaR_split r s
    rw [a,eq,zero_smul,Limits.zero_comp] at h
    exact id_nonzero q h.symm
  exact ⟨Units.mk0 k ne,a⟩

/-- On a square orbit, the coefficient of the increasing path determines
all other entries by naturality of the cup and the trivalent vertex. -/
theorem square (l : Left X m n) (r : Right Y m p) (s : Left X p q) (t : Right Y n q)
    [Simple q] (hl : s.localData = l.localData) (hr : t.localData = r.localData) :
    ∃ k : ℂˣ, Square l r s t k := by
  obtain ⟨k,h⟩ := first_slide l r.up s.up t
  refine ⟨k,h.entry,?_,(h.loopL hl).one,?_,(h.loopR hr).one,?_,?_,
    ((h.downL hl).loopR hr.symm).one,((h.loopL hl).loopR rfl).one⟩
  · simpa only [inv_inv] using (h.downL hl).entry
  · simpa only [inv_inv] using (h.downR hr).entry
  · simpa only [inv_inv] using ((h.downL hl).downR hr.symm).entry
  · simpa only [inv_one,Units.val_one] using ((h.loopL hl).downR rfl).entry

end CatLib.Fibonacci
