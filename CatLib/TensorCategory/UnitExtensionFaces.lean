/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:09:39 +08:00
-/
module

public import CatLib.TensorCategory.UnitExtensionTensor
public import CatLib.TensorCategory.Classification

/-! # The first two layers of the tensor powers in EGNO 4.4.1

For an extension of the unit, applying the quotient in one slot defines a
map to the preceding tensor power. Their common kernel is the tensor product
of the subobjects. The sum with one lifted entry in each possible position
projects to the same bottom vector under every such map.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitExtension
open CategoryTheory Limits MonoidalCategory Preadditive
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] {V : C}
  (i : 𝟙_ C ⟶ V) (q : V ⟶ 𝟙_ C)

/-- The tensor power of the inclusion, with the units removed. -/
def bottom : (n : ℕ) → 𝟙_ C ⟶ tensorPowerObject V n
  | 0 => 𝟙 _
  | n + 1 => bottom n ≫ incl i _

/-- The tensor power of the quotient. -/
def top : (n : ℕ) → tensorPowerObject V n ⟶ 𝟙_ C
  | 0 => 𝟙 _
  | n + 1 => proj q _ ≫ top n

/-- Apply the quotient in slot j, indexing from the left. -/
def face (q : V ⟶ 𝟙_ C) : (n : ℕ) → Fin (n + 1) → (tensorPowerObject V (n + 1) ⟶ tensorPowerObject V n)
  | 0 => fun _ => proj q _
  | n + 1 => Fin.cases (proj q _) (fun j => V ◁ face q n j)

theorem face_zero (n : ℕ) : face q n 0 = proj q (tensorPowerObject V n) := by
  cases n <;> rfl

theorem face_succ (n : ℕ) (j : Fin (n + 1)) : face q (n + 1) j.succ = V ◁ face q n j := rfl

theorem face_top (n : ℕ) (j : Fin (n + 1)) :
    face q n j ≫ top q n = top q (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases j using Fin.cases with
    | zero => rw [face_zero]; rfl
    | succ j =>
      rw [face_succ]
      exact (proj_naturality_assoc q (face q n j) (top q n)).trans
        (congrArg (proj q (tensorPowerObject V (n+1)) ≫ ·) (ih j))

end

section
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {V P : C} {i : 𝟙_ C ⟶ V} {q : V ⟶ 𝟙_ C}

theorem bottom_face (w : i ≫ q = 0) (n : ℕ) (j : Fin (n + 1)) :
    bottom i (n + 1) ≫ face q n j = 0 := by
  induction n with
  | zero =>
    rw [Fin.eq_zero j, face_zero, bottom, Category.assoc, incl_proj w, comp_zero]
  | succ n ih =>
    cases j using Fin.cases with
    | zero => rw [face_zero, bottom, Category.assoc, incl_proj w, comp_zero]
    | succ j =>
      rw [face_succ, bottom, Category.assoc, incl_naturality, ← Category.assoc, ih, zero_comp]

/-- The sum of vectors obtained by lifting just one factor. -/
def first (i : 𝟙_ C ⟶ V) (v : P ⟶ V) : (n : ℕ) → P ⟶ tensorPowerObject V n
  | 0 => 0
  | n + 1 => v ≫ insert (bottom i n) + first i v n ≫ incl i _

theorem first_face (w : i ≫ q = 0) {v : P ⟶ V} {p : P ⟶ 𝟙_ C} (hv : v ≫ q = p)
    (n : ℕ) (j : Fin (n + 1)) : first i v (n + 1) ≫ face q n j = p ≫ bottom i n := by
  induction n with
  | zero =>
    rw [Fin.eq_zero j, face_zero, first, add_comp, Category.assoc, insert_proj,
      ← Category.assoc, hv, Category.assoc, incl_proj w, comp_zero, add_zero]
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      rw [face_zero, first, add_comp, Category.assoc, insert_proj, ← Category.assoc, hv,
        Category.assoc, incl_proj w, comp_zero, add_zero]
    | succ j =>
      rw [face_succ, first, add_comp, Category.assoc, insert_naturality, bottom_face w,
        insert_zero, comp_zero, zero_add, Category.assoc, incl_naturality, ← Category.assoc, ih,
        Category.assoc]
      rfl

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
  {V P : C} {i : 𝟙_ C ⟶ V} {q : V ⟶ 𝟙_ C} {w : i ≫ q = 0}
  (h : (ShortComplex.mk i q w).ShortExact)
include k h

theorem mono_bottom (n : ℕ) : Mono (bottom i n) := by
  induction n with
  | zero => rw [bottom]; infer_instance
  | succ n ih =>
    have : Mono (incl i (tensorPowerObject V n)) := (shortExact k _ h).mono_f
    rw [bottom]
    infer_instance

theorem epi_top (n : ℕ) : Epi (top q n) := by
  induction n with
  | zero => rw [top]; infer_instance
  | succ n ih =>
    have : Epi (proj q (tensorPowerObject V n)) := (shortExact k _ h).epi_g
    rw [top]
    infer_instance

/-- The common kernel of the n+1 projections is precisely the bottom copy of the unit. -/
theorem factors_bottom (n : ℕ) (z : P ⟶ tensorPowerObject V (n + 1))
    (hz : ∀ j, z ≫ face q n j = 0) :
    ∃ b : P ⟶ 𝟙_ C, b ≫ bottom i (n + 1) = z := by
  induction n with
  | zero =>
    have e := hz 0
    rw [face_zero] at e
    have := (shortExact k (tensorPowerObject V 0) h).mono_f
    obtain ⟨b, hb⟩ := (shortExact k (tensorPowerObject V 0) h).exact.lift' z e
    exact ⟨b, by rw [bottom, bottom, Category.id_comp]; exact hb⟩
  | succ n ih =>
    have e := hz 0
    rw [face_zero] at e
    have := (shortExact k (tensorPowerObject V (n + 1)) h).mono_f
    obtain ⟨y, hy⟩ := (shortExact k (tensorPowerObject V (n + 1)) h).exact.lift' z e
    have : Mono (incl i (tensorPowerObject V n)) := (shortExact k _ h).mono_f
    have hy' : y ≫ incl i (tensorPowerObject V (n + 1)) = z := hy
    have kill (j : Fin (n + 1)) : y ≫ face q n j = 0 := by
      apply (cancel_mono (incl i (tensorPowerObject V n))).mp
      rw [zero_comp, Category.assoc, ← incl_naturality, ← Category.assoc, hy',
        ← face_succ, hz]
    obtain ⟨b, hb⟩ := ih y kill
    exact ⟨b, by rw [bottom, ← Category.assoc, hb, hy']⟩

end CatLib.UnitExtension
