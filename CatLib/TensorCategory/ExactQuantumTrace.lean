/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:01:29 +08:00
-/
module

public import CatLib.TensorCategory.QuantumTraceLaws
public import Mathlib.CategoryTheory.Abelian.Basic

/-! # Additivity of quantum traces on short exact sequences (EGNO 4.7.5)

The coevaluation of the quotient need not lift to the middle object.
Pulling back along an epimorphism supplies a local lift. Subtracting this
lift from the middle coevaluation leaves a map through the subobject.
Closing these two terms gives the desired traces. The argument works with
values in the endomorphisms of the unit, even when the unit is not simple.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C]

/-- The diagram chase shared by the two traces. The maps `u, v, w` are the
three cups and `a, b, c` their closures. The middle cup projects to the
quotient cup along `p` and restricts to the subobject cup along `r`. -/
theorem add_closures (F : C ⥤ C) [F.Additive] [F.PreservesEpimorphisms] {I J A B Q L R U V : C}
    (u : I ⟶ A) (v : I ⟶ B) (w : I ⟶ Q)
    (a : F.obj A ⟶ J) (b : F.obj B ⟶ J) (c : F.obj Q ⟶ J)
    (i : L ⟶ B) (p : B ⟶ V) (j : R ⟶ B) (q : R ⟶ Q) (k : Q ⟶ V)
    (m : L ⟶ A) (n : A ⟶ U) (r : B ⟶ U) [Mono n] [Epi q]
    (lift : ∀ ⦃T : C⦄ (f : T ⟶ B), f ≫ p = 0 → ∃ d : T ⟶ L, d ≫ i = f)
    (vp : v ≫ p = w ≫ k) (jp : j ≫ p = q ≫ k)
    (vr : v ≫ r = u ≫ n) (ir : i ≫ r = m ≫ n) (jr : j ≫ r = 0)
    (ib : F.map i ≫ b = F.map m ≫ a) (jb : F.map j ≫ b = F.map q ≫ c) :
    F.map v ≫ b = F.map u ≫ a + F.map w ≫ c := by
  let s := pullback.snd q w
  let l := pullback.fst q w
  have hl : l ≫ q = s ≫ w := pullback.condition
  obtain ⟨d, hd⟩ := lift (s ≫ v - l ≫ j) (by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, vp, jp,
      ← Category.assoc l, hl, Category.assoc, sub_self])
  have sub : d ≫ m = s ≫ u := by
    apply (cancel_mono n).mp
    rw [Category.assoc, Category.assoc, ← ir, ← vr, ← Category.assoc, hd,
      Preadditive.sub_comp, Category.assoc, Category.assoc, jr, comp_zero, sub_zero]
  apply (cancel_epi (F.map s)).mp
  rw [← Category.assoc, ← F.map_comp, sub_eq_iff_eq_add.mp hd.symm, F.map_add,
    Preadditive.add_comp, F.map_comp, F.map_comp, Category.assoc, Category.assoc, ib, jb,
    ← Category.assoc (F.map d), ← F.map_comp, sub, ← Category.assoc (F.map l),
    ← F.map_comp, hl, Preadditive.comp_add, F.map_comp, F.map_comp,
    Category.assoc, Category.assoc]

variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]

omit [Abelian C] [MonoidalPreadditive C] in
/-- Slide an inclusion or projection across the cap with the given
double-dual maps. -/
private theorem left_cap {X Y : C} (f : X ⟶ Y)
    {a : X ⟶ (doubleDual C).obj X} {b : Y ⟶ (doubleDual C).obj Y}
    (hf : f ≫ b = a ≫ (doubleDual C).map f) :
    f ▷ (Yᘁ : C) ≫ b ▷ (Yᘁ : C) ≫ ε_ (Yᘁ) ((Yᘁ)ᘁ) =
      X ◁ (fᘁ) ≫ a ▷ (Xᘁ : C) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) := by
  rw [← Category.assoc, ← comp_whiskerRight, hf]
  change (a ≫ (fᘁ)ᘁ) ▷ (Yᘁ : C) ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
  exact (whisker_exchange_assoc a (fᘁ) _).symm

/-- EGNO 4.7.5. A map into the double dual compatible with a subobject
and the induced quotient has additive left quantum trace. -/
theorem leftQuantumTrace_shortExact (S : ShortComplex C) (h : S.ShortExact)
    (a : S.X₁ ⟶ (doubleDual C).obj S.X₁) (b : S.X₂ ⟶ (doubleDual C).obj S.X₂)
    (c : S.X₃ ⟶ (doubleDual C).obj S.X₃)
    (hf : S.f ≫ b = a ≫ (doubleDual C).map S.f)
    (hg : S.g ≫ c = b ≫ (doubleDual C).map S.g) :
    leftQuantumTrace b = leftQuantumTrace a + leftQuantumTrace c := by
  let e := tensorRight_shortExact (S.X₂ᘁ) h
  have := e.mono_f
  have : Mono (S.f ▷ (S.X₁ᘁ : C)) := (tensorRight_shortExact (S.X₁ᘁ) h).mono_f
  have : Epi (S.g ▷ (S.X₃ᘁ : C)) := (tensorRight_shortExact (S.X₃ᘁ) h).epi_g
  apply End.ext
  refine add_closures (𝟭 C) (η_ S.X₁ (S.X₁ᘁ)) (η_ S.X₂ (S.X₂ᘁ)) (η_ S.X₃ (S.X₃ᘁ))
    (a ▷ (S.X₁ᘁ : C) ≫ ε_ (S.X₁ᘁ) ((S.X₁ᘁ)ᘁ))
    (b ▷ (S.X₂ᘁ : C) ≫ ε_ (S.X₂ᘁ) ((S.X₂ᘁ)ᘁ))
    (c ▷ (S.X₃ᘁ : C) ≫ ε_ (S.X₃ᘁ) ((S.X₃ᘁ)ᘁ))
    (S.f ▷ (S.X₂ᘁ : C)) (S.g ▷ (S.X₂ᘁ : C)) (S.X₂ ◁ S.gᘁ)
    (S.g ▷ (S.X₃ᘁ : C)) (S.X₃ ◁ S.gᘁ)
    (S.X₁ ◁ S.fᘁ) (S.f ▷ (S.X₁ᘁ : C)) (S.X₂ ◁ S.fᘁ)
    (fun {_} f z => e.exact.lift' f z)
    (coevaluation_comp_rightAdjointMate S.g).symm (whisker_exchange _ _)
    (coevaluation_comp_rightAdjointMate S.f) (whisker_exchange _ _).symm ?_
    (left_cap S.f hf) (left_cap S.g hg).symm
  rw [← whiskerLeft_comp, ← comp_rightAdjointMate, S.zero]
  simp [rightAdjointMate]

/-- A pivotal dimension adds on extensions, with no splitting assumption. -/
theorem PivotalStructure.dim_shortExact (p : PivotalStructure C) (S : ShortComplex C)
    (h : S.ShortExact) : p.dim S.X₂ = p.dim S.X₁ + p.dim S.X₃ :=
  leftQuantumTrace_shortExact S h (p.iso.hom.app _) (p.iso.hom.app _) (p.iso.hom.app _)
    (p.iso.hom.naturality S.f) (p.iso.hom.naturality S.g)

omit [Abelian C] [MonoidalPreadditive C] in
private theorem right_cap {X Y : C} (f : X ⟶ Y)
    {a : X ⟶ (ᘁ(ᘁX) : C)} {b : Y ⟶ (ᘁ(ᘁY) : C)}
    (hf : f ≫ b = a ≫ ᘁ(ᘁf)) :
    (ᘁY : C) ◁ f ≫ (ᘁY : C) ◁ b ≫ ε_ (ᘁ(ᘁY)) (ᘁY) =
      (ᘁf) ▷ X ≫ (ᘁX : C) ◁ a ≫ ε_ (ᘁ(ᘁX)) (ᘁX) := by
  rw [← Category.assoc, ← whiskerLeft_comp, hf, whiskerLeft_comp, Category.assoc,
    leftAdjointMate_comp_evaluation, whisker_exchange_assoc]

/-- EGNO 4.7.5 for the right quantum trace, now tensoring the short
exact sequence on the left by the corresponding duals. -/
theorem rightQuantumTrace_shortExact (S : ShortComplex C) (h : S.ShortExact)
    (a : S.X₁ ⟶ (ᘁ(ᘁS.X₁) : C)) (b : S.X₂ ⟶ (ᘁ(ᘁS.X₂) : C))
    (c : S.X₃ ⟶ (ᘁ(ᘁS.X₃) : C))
    (hf : S.f ≫ b = a ≫ ᘁ(ᘁS.f)) (hg : S.g ≫ c = b ≫ ᘁ(ᘁS.g)) :
    rightQuantumTrace b = rightQuantumTrace a + rightQuantumTrace c := by
  let e := tensorLeft_shortExact (ᘁS.X₂) h
  have := e.mono_f
  have : Mono ((ᘁS.X₁ : C) ◁ S.f) := (tensorLeft_shortExact (ᘁS.X₁) h).mono_f
  have : Epi ((ᘁS.X₃ : C) ◁ S.g) := (tensorLeft_shortExact (ᘁS.X₃) h).epi_g
  apply End.ext
  refine add_closures (𝟭 C) (η_ (ᘁS.X₁) S.X₁) (η_ (ᘁS.X₂) S.X₂) (η_ (ᘁS.X₃) S.X₃)
    ((ᘁS.X₁ : C) ◁ a ≫ ε_ (ᘁ(ᘁS.X₁)) (ᘁS.X₁))
    ((ᘁS.X₂ : C) ◁ b ≫ ε_ (ᘁ(ᘁS.X₂)) (ᘁS.X₂))
    ((ᘁS.X₃ : C) ◁ c ≫ ε_ (ᘁ(ᘁS.X₃)) (ᘁS.X₃))
    ((ᘁS.X₂ : C) ◁ S.f) ((ᘁS.X₂ : C) ◁ S.g) ((ᘁS.g) ▷ S.X₂)
    ((ᘁS.X₃ : C) ◁ S.g) ((ᘁS.g) ▷ S.X₃)
    ((ᘁS.f) ▷ S.X₁) ((ᘁS.X₁ : C) ◁ S.f) ((ᘁS.f) ▷ S.X₂)
    (fun {_} f z => e.exact.lift' f z)
    (coevaluation_comp_leftAdjointMate S.g).symm (whisker_exchange _ _).symm
    (coevaluation_comp_leftAdjointMate S.f) (whisker_exchange _ _) ?_
    (right_cap S.f hf) (right_cap S.g hg).symm
  rw [← comp_whiskerRight, ← comp_leftAdjointMate, S.zero]
  simp [leftAdjointMate]

/-- Starting with the restriction to a stable subobject, descend to the
quotient. Its unique induced map is the last term of the left trace formula. -/
theorem leftQuantumTrace_of_stable (S : ShortComplex C) (h : S.ShortExact)
    (a : S.X₁ ⟶ (doubleDual C).obj S.X₁) (b : S.X₂ ⟶ (doubleDual C).obj S.X₂)
    (hf : S.f ≫ b = a ≫ (doubleDual C).map S.f) :
    ∃! c : S.X₃ ⟶ (doubleDual C).obj S.X₃, S.g ≫ c = b ≫ (doubleDual C).map S.g ∧
      leftQuantumTrace b = leftQuantumTrace a + leftQuantumTrace c := by
  have := h.epi_g
  obtain ⟨c, hc⟩ := h.exact.desc' (b ≫ (doubleDual C).map S.g) (by
    rw [← Category.assoc, hf, Category.assoc, ← Functor.map_comp, S.zero]
    simp [doubleDual, rightAdjointMate])
  exact ⟨c, ⟨hc, leftQuantumTrace_shortExact S h a b c hf hc⟩,
    fun _ d => (cancel_epi S.g).mp (d.1.trans hc.symm)⟩

/-- The induced quotient map and right trace formula for a stable subobject. -/
theorem rightQuantumTrace_of_stable (S : ShortComplex C) (h : S.ShortExact)
    (a : S.X₁ ⟶ (ᘁ(ᘁS.X₁) : C)) (b : S.X₂ ⟶ (ᘁ(ᘁS.X₂) : C))
    (hf : S.f ≫ b = a ≫ ᘁ(ᘁS.f)) :
    ∃! c : S.X₃ ⟶ (ᘁ(ᘁS.X₃) : C), (S.g ≫ c = b ≫ ᘁ(ᘁS.g)) ∧
      rightQuantumTrace b = rightQuantumTrace a + rightQuantumTrace c := by
  have := h.epi_g
  obtain ⟨c, hc⟩ := h.exact.desc' (b ≫ ᘁ(ᘁS.g)) (by
    rw [← Category.assoc, hf, Category.assoc, ← comp_leftAdjointMate, ← comp_leftAdjointMate, S.zero]
    simp [leftAdjointMate])
  exact ⟨c, ⟨hc, rightQuantumTrace_shortExact S h a b c hf hc⟩,
    fun _ d => (cancel_epi S.g).mp (d.1.trans hc.symm)⟩

end CatLib
