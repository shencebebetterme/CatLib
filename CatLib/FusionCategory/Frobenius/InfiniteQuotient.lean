/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:39:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PeriodicAlgebra
public import Mathlib.Order.Zorn

/-! # Maximal kernels of graded quotients nonzero in every degree

Each chain of graded right ideals stabilizes separately in each degree,
by the gap in Frobenius–Perron dimensions. Selecting a maximal kernel
in each degree therefore produces a compatible upper bound. Braided
commutativity ensures that the resulting products descend in both
variables.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace GradedColumn
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {Q : ℕ → C} {P : Algebra Q}

/-- An epic family nonzero in every degree with kernels forming a graded right ideal. -/
structure Factor (P : Algebra Q) where
  obj : ℕ → C
  q (n : ℕ) : Q n ⟶ obj n
  [epi (n : ℕ) : Epi (q n)]
  nonzero (n : ℕ) : ¬ IsZero (obj n)
  right (a b : ℕ) {Y : C} (f : Y ⟶ Q a) (hf : f ≫ q a = 0) :
    f ▷ Q b ≫ P.mul a b ≫ q (a+b) = 0

attribute [instance] Factor.epi

namespace Factor
variable (F : Factor P)

def sec (n : ℕ) : F.obj n ⟶ Q n := by
  let := FusionCategory.projective ℂ (F.obj n)
  exact Projective.factorThru (𝟙 _) (F.q n)

@[reassoc (attr := simp)]
theorem sec_q (n : ℕ) : F.sec n ≫ F.q n = 𝟙 _ := by
  let := FusionCategory.projective ℂ (F.obj n)
  exact Projective.factorThru_comp ..

instance : Preorder (Factor P) where
  le F G := ∀ n {Y : C} (f : Y ⟶ Q n), f ≫ F.q n = 0 → f ≫ G.q n = 0
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h g n _ f hf := g n f (h n f hf)

theorem factor_of_le {F G : Factor P} (h : F ≤ G) (n : ℕ) :
    F.q n ≫ F.sec n ≫ G.q n = G.q n := by
  have eq := h n (F.q n ≫ F.sec n - 𝟙 _) (by
    rw [Preadditive.sub_comp, Category.assoc, F.sec_q, Category.comp_id, Category.id_comp, sub_self])
  rwa [Preadditive.sub_comp, Category.assoc, Category.id_comp, sub_eq_zero] at eq

theorem stable {F G : Factor P} (h : F ≤ G) (n : ℕ)
    (hsize : ⌊fusionFPDim ℂ (F.obj n)⌋₊ ≤ ⌊fusionFPDim ℂ (G.obj n)⌋₊)
    {Y : C} (f : Y ⟶ Q n) (hf : f ≫ G.q n = 0) : f ≫ F.q n = 0 := by
  let t := F.sec n ≫ G.q n
  have et : F.q n ≫ t = G.q n := factor_of_le h n
  let : Epi t := epi_of_epi_fac et
  have it : IsIso t := by
    by_contra ne
    have gap := fusionFPDim_gap_of_epi ℂ t ne
    have upper := Nat.lt_floor_add_one (fusionFPDim ℂ (F.obj n))
    have lower := Nat.floor_le (show 0 ≤ fusionFPDim ℂ (G.obj n) from
      zero_le_one.trans (one_le_fusionFPDim_of_nonzero ℂ _ (G.nonzero n)))
    have cast := (Nat.cast_le (α := ℝ)).mpr hsize
    linarith
  apply (cancel_mono t).mp
  rw [Category.assoc, et, hf, zero_comp]

theorem chain_bound (S : Set (Factor P)) (hc : IsChain (· ≤ ·) S) (hs : S.Nonempty) :
    BddAbove S := by
  have ex (n : ℕ) : ∃ F ∈ S, ∀ G ∈ S, ∀ {Y : C} (f : Y ⟶ Q n),
      f ≫ G.q n = 0 → f ≫ F.q n = 0 := by
    let size (F : Factor P) := ⌊fusionFPDim ℂ (F.obj n)⌋₊
    have e : ∃ k : ℕ, ∃ F ∈ S, size F = k := ⟨_, hs.choose, hs.choose_spec, rfl⟩
    obtain ⟨F, hf, he⟩ := Nat.find_spec e
    refine ⟨F, hf, fun G hg Y f hz => ?_⟩
    rcases hc.total hf hg with h | h
    · exact stable h n (he.trans_le (Nat.find_min' e ⟨G, hg, rfl⟩)) f hz
    · exact h n f hz
  choose L hL maxL using ex
  let R : Factor P :=
    { obj := fun n => (L n).obj n
      q := fun n => (L n).q n
      nonzero := fun n => (L n).nonzero n
      right := by
        intro a b Y f hf
        rw [← Category.assoc]
        apply maxL (a+b) (L a) (hL a)
        rw [Category.assoc]
        exact (L a).right a b f hf }
  exact ⟨R, fun G hg n _ f hf => maxL n G hg f hf⟩

theorem exists_max (P : Algebra Q) (hq : ∀ n, ¬ IsZero (Q n)) :
    ∃ F : Factor P, IsMax F := by
  let Z : Factor P :=
    { obj := Q
      q := fun n => 𝟙 _
      nonzero := hq
      right := by
        intro a b Y f hf
        rw [Category.comp_id] at hf
        simp [hf] }
  let : Nonempty (Factor P) := ⟨Z⟩
  exact zorn_le_nonempty chain_bound

theorem cast_q {a b : ℕ} (e : a = b) :
    eqToHom (congrArg Q e) ≫ F.q b = F.q a ≫ eqToHom (congrArg F.obj e) := by
  subst b
  simp

private theorem project_left (a b : ℕ) :
    (F.q a ≫ F.sec a) ▷ Q b ≫ P.mul a b ≫ F.q (a+b) = P.mul a b ≫ F.q (a+b) := by
  have eq := F.right a b (F.q a ≫ F.sec a - 𝟙 _) (by
    rw [Preadditive.sub_comp, Category.assoc, F.sec_q, Category.comp_id, Category.id_comp, sub_self])
  have sub : (F.q a ≫ F.sec a - 𝟙 _) ▷ Q b = (F.q a ≫ F.sec a) ▷ Q b - 𝟙 (Q a) ▷ Q b :=
    (tensorRight (Q b)).map_sub (f := F.q a ≫ F.sec a) (g := 𝟙 _)
  rwa [sub, Preadditive.sub_comp,
    id_whiskerRight, Category.id_comp, sub_eq_zero] at eq

private theorem project_right (a b : ℕ) :
    Q a ◁ (F.q b ≫ F.sec b) ≫ P.mul a b ≫ F.q (a+b) = P.mul a b ≫ F.q (a+b) := by
  apply (cancel_epi (β_ (Q b) (Q a)).hom).mp
  rw [← braiding_naturality_left_assoc, reassoc_of% (P.braid b a), F.cast_q (Nat.add_comm b a),
    reassoc_of% (F.project_left b a)]

def mul (a b : ℕ) : F.obj a ⊗ F.obj b ⟶ F.obj (a+b) :=
  (F.sec a ⊗ₘ F.sec b) ≫ P.mul a b ≫ F.q (a+b)

@[reassoc]
theorem q_mul (a b : ℕ) :
    (F.q a ⊗ₘ F.q b) ≫ F.mul a b = P.mul a b ≫ F.q (a+b) := by
  rw [mul, tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_def, Category.assoc,
    F.project_right, F.project_left]

theorem epi_mul (epi : ∀ a b, Epi (P.mul a b)) (a b : ℕ) : Epi (F.mul a b) :=
  epi_of_epi_fac (F.q_mul a b)

def algebra : Algebra F.obj where
  mul := F.mul
  braid a b := by
    rw [mul, mul, ← braiding_naturality_assoc, reassoc_of% (P.braid a b),
      F.cast_q (Nat.add_comm a b), Category.assoc, Category.assoc]
  assoc a b c := by
    have h : Epi ((F.q a ⊗ₘ F.q b) ⊗ₘ F.q c) := by
      refine epi_of_epi_fac (f := ((F.sec a ⊗ₘ F.sec b) ⊗ₘ F.sec c)) (h := 𝟙 _) ?_
      simp only [tensorHom_comp_tensorHom, sec_q, id_tensorHom_id]
    apply (cancel_epi ((F.q a ⊗ₘ F.q b) ⊗ₘ F.q c)).mp
    rw [tensorHom_comp_whiskerRight_assoc, F.q_mul,
      ← whiskerRight_comp_tensorHom_assoc, F.q_mul_assoc, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc, F.q_mul, ← whiskerLeft_comp_tensorHom_assoc, F.q_mul,
      ← F.cast_q (Nat.add_assoc a b c), reassoc_of% (P.assoc a b c)]

theorem right_unit (η : 𝟙_ C ⟶ Q 0)
    (unit : ∀ a, Q a ◁ η ≫ P.mul a 0 = (ρ_ _).hom) (a : ℕ) :
    F.obj a ◁ (η ≫ F.q 0) ≫ F.algebra.mul a 0 = (ρ_ _).hom := by
  have ep : Epi (F.q a ▷ 𝟙_ C) := by
    refine epi_of_epi_fac (f := F.sec a ▷ 𝟙_ C) (h := 𝟙 _) ?_
    rw [← comp_whiskerRight, sec_q, id_whiskerRight]
  apply (cancel_epi (F.q a ▷ 𝟙_ C)).mp
  change _ ≫ _ ≫ F.mul a 0 = _
  rw [← MonoidalCategory.tensorHom_def_assoc, ← whiskerLeft_comp_tensorHom_assoc, F.q_mul,
    ← Category.assoc, unit]
  exact (rightUnitor_naturality _).symm

def comp (G : Factor F.algebra) : Factor P where
  obj := G.obj
  q n := F.q n ≫ G.q n
  nonzero := G.nonzero
  right := by
    intro a b Y f hf
    have e := G.right a b (f ≫ F.q a) (by rwa [Category.assoc])
    change (f ≫ F.q a) ▷ F.obj b ≫ F.mul a b ≫ G.q (a+b) = 0 at e
    rw [← F.q_mul_assoc, whiskerRight_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_def'_assoc, e, comp_zero]

theorem le_comp (G : Factor F.algebra) : F ≤ F.comp G := by
  intro n Y f hf
  change f ≫ F.q n ≫ G.q n = 0
  rw [← Category.assoc, hf, zero_comp]

theorem mono_of_maximal (h : IsMax F) (G : Factor F.algebra) (n : ℕ) : Mono (G.q n) := by
  apply Preadditive.mono_of_cancel_zero
  intro X f hf
  have e := h (F.le_comp G) n (f ≫ F.sec n) (by
    change (f ≫ F.sec n) ≫ F.q n ≫ G.q n = 0
    rw [Category.assoc, sec_q_assoc, hf])
  rwa [Category.assoc, sec_q, Category.comp_id] at e

end Factor

end GradedColumn

end CatLib.Frobenius
