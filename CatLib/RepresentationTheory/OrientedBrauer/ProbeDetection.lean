/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:12:45 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.ProbeGrowth

/-! # Balanced probes detect maps to the unit

A word admitting a nonzero functional is the dual of a matched
row. A permutation orders this row into complementary pairs. This
makes the probe family sufficient to test every functional, even
after sums and retracts.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : Type} [Field k] {t : k} {σ : Option k} {l m : List Bool} {x : Bool}

theorem Insert.perm (p : Insert x l m) : m.Perm (x :: l) := by
  induction p with
  | here => exact .refl _
  | there y p ih => exact (ih.cons y).trans (.swap x y _)

omit [Field k] in
theorem balanced_succ (σ : Option k) (n : ℕ) :
    (true :: dualColor σ true :: balanced (dualColor σ) n).Perm
      (balanced (dualColor σ) (n+1)) := by
  cases σ with
  | none =>
    change (true :: false :: Weight.mixed n n).Perm (true :: _)
    exact .cons true List.perm_middle.symm
  | some s =>
    simp only [balanced,dualColor,Option.isSome_some,ite_true]
    rw [show 2*(n+1) = 2*n+2 by omega]
    exact .refl _

omit [Field k] in
theorem Matching.perm_balanced (a : Matching (dualColor σ) l) (hl : Canonical σ l) :
    ∃ n, l.Perm (balanced (dualColor σ) n) := by
  induction a with
  | nil => exact ⟨0,by cases σ <;> exact .refl _⟩
  | @pair y u v p a ih =>
    have hu : Canonical σ u := by
      intro e x hx
      exact hl e x (.tail _ (p.perm.mem_iff.mpr (.tail _ hx)))
    obtain ⟨n,h⟩ := ih hu
    have first : (y :: dualColor σ y :: u).Perm (true :: dualColor σ true :: u) := by
      cases y with
      | true => exact .refl _
      | false =>
        cases σ with
        | none => exact .swap true false u
        | some s => exact (Bool.false_ne_true (hl rfl false (.head _))).elim
    exact ⟨n+1,(p.perm.cons y).trans
      (first.trans ((List.Perm.cons true (h.cons _)).trans (balanced_succ σ n)))⟩

theorem word_perm (t : k) (σ : Option k) (h : l.Perm m) :
    Nonempty (word t σ l ≅ word t σ m) := by
  induction h with
  | nil => exact ⟨Iso.refl _⟩
  | cons x _ ih => exact ⟨whiskerLeftIso (strand t σ x) ih.some⟩
  | swap x y l =>
    exact ⟨⟨exchange (strand t σ y) (strand t σ x) (word t σ l),
      exchange (strand t σ x) (strand t σ y) (word t σ l),
      exchange_cancel _ _ _,exchange_cancel _ _ _⟩⟩
  | trans _ _ i j => exact ⟨i.some ≪≫ j.some⟩

theorem matched_of_functional (hl : Canonical σ l) (f : testWord t σ l ⟶ 𝟙_ _)
    (h : f ≠ 0) : Nonempty (Matching (dualColor σ) l) := by
  by_contra! no
  have hc := canonical_cups t hl
  rw [cups, Set.range_eq_empty, Submodule.span_empty] at hc
  apply h
  apply (testEquiv l _).injective
  rw [map_zero]
  have zero : ∀ f : 𝟙_ (Word t σ) ⟶ word t σ l, f = 0 :=
    fun g => by
      change g ∈ (⊥ : Submodule k _)
      rw [hc]
      exact Submodule.mem_top
  have zero' : ∀ f : 𝟙_ (Word t σ) ⟶ word t σ (l ++ []), f = 0 := by
    rw [List.append_nil]
    exact zero
  exact zero' _

theorem exists_probe_iso {X : Word t σ} (f : X ⟶ 𝟙_ _) (h : f ≠ 0) :
    ∃ n, Nonempty (probe t σ n ≅ X) := by
  let l := prepend σ (ᘁX).boundary []
  have hl : Canonical σ l := canonical_prepend σ _ (by simp [Canonical])
  let e : testWord t σ l ≅ X := rightDualIso HasRightDual.exact
    (exactPairingCongrLeft (Y := X) (rowIso (ᘁX)).symm)
  have nz : e.hom ≫ f ≠ 0 := by simpa using h
  obtain ⟨a⟩ := matched_of_functional hl _ nz
  obtain ⟨n,p⟩ := a.perm_balanced hl
  obtain ⟨i⟩ := word_perm t σ p
  exact ⟨n,⟨rightDualIso HasRightDual.exact
    (exactPairingCongrLeft (Y := X) (i.symm ≪≫ (rowIso (ᘁX)).symm))⟩⟩

local notation "I" => inclusion (Word t σ)

theorem probe_detects {D : Completed t σ} (g : D ⟶ (I).obj (𝟙_ _))
    (h : ∀ n (f : test t σ n ⟶ D), f ≫ g = 0) : g = 0 := by
  obtain ⟨p,r,e⟩ := exists_word_retract D
  have hz (i : D.X.ι) : r i ≫ g = 0 := by
    obtain ⟨f,hf⟩ := (I).map_surjective (r i ≫ g)
    by_cases z : f = 0
    · rw [← hf,z,Functor.map_zero]
    obtain ⟨n,⟨a⟩⟩ := exists_probe_iso f z
    apply (cancel_epi ((I).mapIso a).hom).mp
    rw [comp_zero, ← Category.assoc]
    exact h n _
  calc
    g = 𝟙 D ≫ g := (Category.id_comp _).symm
    _ = 0 := by rw [← e,Preadditive.sum_comp]; simp [Category.assoc,hz]

end CatLib.OrientedBrauer
