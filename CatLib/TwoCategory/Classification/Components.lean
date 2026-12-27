/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Simple objects and components of finite semisimple 2-categories.
-/
public import CatLib.CategoryTheory.Bicategory.DirectSum.ZeroComposite
public import CatLib.CategoryTheory.Linear.Semisimple
public import CatLib.CategoryTheory.Bicategory.HomModule.Condensed

@[expose] public section
/-! # Simple objects and components of finite semisimple 2-categories -/

universe w w' v u

open CategoryTheory Bicategory Limits

namespace CatLib.TwoCategory

section Category

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A retract of a zero object is a zero object. -/
theorem isZero_of_retract {X Y : C} (h : Retract X Y) (hY : IsZero Y) : IsZero X := by
  rw [IsZero.iff_id_eq_zero, ← h.retract, hY.eq_zero_of_tgt h.i, zero_comp]

variable [CatLib.HasSchurDecomposition C]

/-- In a semisimple category a nonzero morphism out of a simple object has a retraction. -/
theorem exists_retraction_of_simple {X S : C} [Simple S] {f : S ⟶ X} (hf : f ≠ 0) :
    ∃ r : X ⟶ S, f ≫ r = 𝟙 S := by
  obtain ⟨T, hT, ⟨_, p, _⟩, hp⟩ := CatLib.HasSimpleBiproducts.exists_simple_retract_of_comp_ne_zero hf
  have := CatLib.HasSchurDecomposition.isIso_of_ne_zero inferInstance inferInstance hp
  exact ⟨p ≫ inv (f ≫ p), by rw [← Category.assoc]; simp⟩

end Category

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

section Linear

include k

variable (k) in
/-- Whiskering on the left with a 1-morphism is additive. -/
theorem precomp_additive {a b : B} (c : B) (f : a ⟶ b) : (precomp c f).Additive where
  map_add {_ _ η θ} := LocallyLinear.whiskerLeft_add (k := k) f η θ

variable (k) in
/-- Whiskering on the right with a 1-morphism is additive. -/
theorem postcomp_additive {b c : B} (a : B) (f : b ⟶ c) : (postcomp a f).Additive where
  map_add {_ _ η θ} := LocallyLinear.add_whiskerRight (k := k) η θ f

variable (k) in
/-- A composite with a zero second factor is zero. -/
theorem isZero_comp_right {a b c : B} (f : a ⟶ b) {g : b ⟶ c} (hg : IsZero g) :
    IsZero (f ≫ g) :=
  have := precomp_additive k c f
  (precomp c f).map_isZero hg

variable (k) in
/-- A composite with a zero first factor is zero. -/
theorem isZero_comp_left {a b c : B} {f : a ⟶ b} (hf : IsZero f) (g : b ⟶ c) :
    IsZero (f ≫ g) :=
  have := postcomp_additive k a g
  (postcomp a g).map_isZero hf

end Linear

/-- A decomposition of an object into objects with simple identity: inclusions and projections
whose composites are identities or zero, and a biproduct presentation of the identity. -/
structure SimpleSummands (X : B) where
  /-- The number of summands. -/
  n : ℕ
  /-- The summands. -/
  obj : Fin n → B
  /-- The inclusions. -/
  ι : ∀ i, obj i ⟶ X
  /-- The projections. -/
  ρ : ∀ i, X ⟶ obj i
  /-- Each summand has a simple identity. -/
  simple : ∀ i, Simple (𝟙 (obj i))
  /-- An inclusion followed by its projection is the identity. -/
  unit : ∀ i, ι i ≫ ρ i ≅ 𝟙 (obj i)
  /-- Different summands are orthogonal. -/
  orth : ∀ i j, i ≠ j → IsZero (ι i ≫ ρ j)
  /-- The identity as a biproduct. -/
  bicone : Bicone fun i => ρ i ≫ ι i
  /-- The bicone is a biproduct. -/
  isBilimit : bicone.IsBilimit
  /-- Its point is the identity. -/
  ptIso : bicone.pt ≅ 𝟙 X

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Right whiskering with a 1-morphism `r` is injective if an identity is a retract of
`r ≫ l`. -/
theorem eq_of_whiskerRight_retract {x a c : B} {r : c ⟶ a} {l : a ⟶ c}
    (h : Retract (𝟙 c) (r ≫ l)) {f f' : x ⟶ c} {θ θ' : f ⟶ f'} (e : θ ▷ r = θ' ▷ r) :
    θ = θ' := by
  have key (t : f ⟶ f') : t = (ρ_ f).inv ≫ f ◁ h.i ≫ (α_ f r l).inv ≫ (t ▷ r) ▷ l ≫
      (α_ f' r l).hom ≫ f' ◁ h.r ≫ (ρ_ f').hom := by
    calc t = (ρ_ f).inv ≫ f ◁ (h.i ≫ h.r) ≫ t ▷ 𝟙 c ≫ (ρ_ f').hom := by simp
      _ = (ρ_ f).inv ≫ f ◁ h.i ≫ t ▷ (r ≫ l) ≫ f' ◁ h.r ≫ (ρ_ f').hom := by
        rw [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
      _ = _ := by simp only [whiskerRight_comp, Category.assoc]
  rw [key θ, key θ', e]

variable (hB : IsFiniteSemisimpleTwoCategory B k)

include hB

/-- A simple summand of an identity is split by an object with simple identity. -/
theorem exists_simple_split [IsAlgClosed k] {X : B} {p : X ⟶ X} [Simple p]
    (h : Retract p (𝟙 X)) :
    ∃ (c : B) (ι : c ⟶ X) (ρ : X ⟶ c), Simple (𝟙 c) ∧ Nonempty (ι ≫ ρ ≅ 𝟙 c) ∧
      Nonempty (ρ ≫ ι ≅ p) := by
  let _ := retractIdMonObj (i := h.i) (q := h.r) h.retract
  obtain ⟨c, l, r, S, hS⟩ :=
    hB.separableMonadsSplit X p (isSeparableMonad_retractId h.retract)
  have hp : ∀ f : p ⟶ p, ∃ t : k, f = t • 𝟙 p :=
    SemisimpleAbelian.exists_smul_id_of_division k
      (fun f => (eq_or_ne f 0).imp_right ((hB.isFiniteSemisimple X X).isIso_of_ne_zero inferInstance inferInstance))
      ((hB.isFiniteSemisimple X X).finiteDimensional_hom p p)
  have hc : Simple (𝟙 c) := simple_id_of_splitting (section_ S.adj.counit) S.adj.counit
    (IsSplitEpi.id _) S.ψ (hB.isFiniteSemisimple c c) (Simple.not_isZero p) hp
  have hm : IsIso (monadMul p) :=
    ⟨(ρ_ p).inv ≫ p ◁ h.r, retractId_mul_hom_inv h.retract, by
      change ((ρ_ p).inv ≫ p ◁ h.r) ≫ p ◁ h.i ≫ (ρ_ p).hom = 𝟙 p
      rw [Category.assoc]
      erw [(retractIdMonObj h.retract).mul_one]
      exact Iso.inv_hom_id _⟩
  have hiso : IsIso (l ◁ (S.adj.counit ▷ r)) := by
    have e := S.mul_ψ
    have : IsIso ((α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ (S.adj.counit ▷ r) ≫
        l ◁ (λ_ r).hom ≫ S.ψ.hom) := by
      rw [e]
      infer_instance
    have h1 := IsIso.of_isIso_comp_left (α_ l r (l ≫ r)).hom
      (l ◁ (α_ r l r).inv ≫ l ◁ (S.adj.counit ▷ r) ≫ l ◁ (λ_ r).hom ≫ S.ψ.hom)
    have h2 := IsIso.of_isIso_comp_left (l ◁ (α_ r l r).inv)
      (l ◁ (S.adj.counit ▷ r) ≫ l ◁ (λ_ r).hom ≫ S.ψ.hom)
    exact IsIso.of_isIso_comp_right (l ◁ (S.adj.counit ▷ r)) (l ◁ (λ_ r).hom ≫ S.ψ.hom)
  let R : Retract (𝟙 c) (r ≫ l) := ⟨section_ S.adj.counit, S.adj.counit, IsSplitEpi.id _⟩
  have he : (S.adj.counit ≫ section_ S.adj.counit) ▷ r = 𝟙 (r ≫ l) ▷ r := by
    refine eq_of_whiskerLeft_eq_of_section R.i R.r R.retract (l := l) (r := r) ?_
    rw [← cancel_mono (l ◁ (S.adj.counit ▷ r)), ← whiskerLeft_comp, ← comp_whiskerRight]
    simp
  have e : r ≫ l ≅ 𝟙 c :=
    ⟨S.adj.counit, section_ S.adj.counit, eq_of_whiskerRight_retract R he, IsSplitEpi.id _⟩
  exact ⟨c, r, l, hc, ⟨e⟩, ⟨S.ψ⟩⟩

/-- Every object of a finite semisimple 2-category is a direct sum of simple objects. -/
theorem exists_simpleSummands [IsAlgClosed k] (X : B) : Nonempty (SimpleSummands X) := by
  have := (hB.isFiniteSemisimple X X).1
  obtain ⟨n, p, b, hp, ⟨hb⟩, ⟨e₀⟩⟩ := CatLib.HasSimpleBiproducts.decompose (𝟙 X)
  let e := e₀.symm
  have hsplit (i : Fin n) : ∃ (c : B) (ι : c ⟶ X) (ρ : X ⟶ c), Simple (𝟙 c) ∧
      Nonempty (ι ≫ ρ ≅ 𝟙 c) ∧ Nonempty (ρ ≫ ι ≅ p i) :=
    haveI := hp i
    exists_simple_split hB ⟨b.ι i ≫ e.hom, e.inv ≫ b.π i, by simp⟩
  choose c ι ρ hc u f using hsplit
  let g (i : Fin n) : ρ i ≫ ι i ≅ p i := (f i).some
  let d : Bicone fun i => ρ i ≫ ι i :=
    { pt := b.pt
      π := fun i => b.π i ≫ (g i).inv
      ι := fun i => (g i).hom ≫ b.ι i
      ι_π := fun i j => by
        split_ifs with h
        · subst h
          simp
        · simp [reassoc_of% bicone_ι_π_ne b h] }
  have hd : d.IsBilimit := isBilimitOfTotal d <| by
    simp [d, IsBilimit.total hb]
  refine ⟨{ n := n, obj := c, ι := ι, ρ := ρ, simple := hc, unit := fun i => (u i).some,
            orth := fun i j hij => ?_, bicone := d, isBilimit := hd, ptIso := e }⟩
  have hpp : IsZero (p i ≫ p j) :=
    isZero_comp_of_retract_id (b.ι i ≫ e.hom) (e.inv ≫ b.π i) (b.ι j ≫ e.hom) (e.inv ≫ b.π j)
      (by simp) (by simp) (by simp [bicone_ι_π_ne b hij])
  exact (isZero_comp_right k (ι i) (isZero_comp_left k hpp (ρ j))).of_iso
    (whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (u i).some.symm (ι i) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (ι i) (g i)) (ρ j) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (ι i) (whiskerLeftIso (p i)
        ((ρ_ _).symm ≪≫ whiskerLeftIso (ρ j) (u j).some.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (g j) (ρ j)) ≪≫ (α_ _ _ _).symm))

end CatLib.TwoCategory
