/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:23:38 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Holonomy
public import CatLib.BraidGroup.Configuration.Triangle

/-! # Paths into the chambers of a configuration

An admissible permutation decides the real-part ties of a configuration. Stretching
horizontally in the prescribed order ends at the standard unordered base point.
-/

@[expose] public section

open Equiv Function Filter Topology
open scoped unitInterval

namespace CatLib.PlaneConfiguration

noncomputable section

variable {n : ℕ} {x y : Unordered n} {p q : Perm (Fin n)}

def base (n : ℕ) : Unordered n where
  val i := (i.val : ℂ) + 1
  property := by
    intro i j h
    apply key_lt_iff.mpr
    exact Or.inl (by simpa using (show (i.val : ℝ) < j.val from by exact_mod_cast h))

/-- Forgetting labels. Used only on injective tuples. -/
def project (x : Fin n → ℂ) : Unordered n := by
  classical
  exact if h : Injective x then sort ⟨x,h⟩ else base n

lemma project_eq {z : Fin n → ℂ} (hz : Injective z) : project z = sort ⟨z,hz⟩ := by
  rw [project, dite_eq_left hz]

@[simp] lemma project_val (x : Unordered n) : project x.val = x := by
  rw [project_eq (unordered_injective _)]
  exact sort_ordered x

lemma project_comp {z : Fin n → ℂ} (hz : Injective z) (p : Perm (Fin n)) :
    project (z ∘ p) = project z := by
  rw [project_eq (hz.comp p.injective),project_eq hz]
  obtain ⟨q,hq⟩ := sort_eq_iff.mp (rfl : sort ⟨z,hz⟩ = sort ⟨z,hz⟩)
  exact sort_eq_iff.mpr ⟨q * p, congrArg (fun f : Fin n → ℂ => f ∘ p) hq⟩

@[simp] lemma project_perm (x : Unordered n) (p : Perm (Fin n)) :
    project (x.val ∘ p) = x := by rw [project_comp (unordered_injective _), project_val]

lemma continuous_project {T : Type*} [TopologicalSpace T] {f : T → Fin n → ℂ}
    (hf : Continuous f) (hi : ∀ t, Injective (f t)) : Continuous fun t => project (f t) := by
  simp_rw [fun t => project_eq (hi t)]
  exact continuous_sort.comp (hf.subtype_mk _)

def seg (x y : Fin n → ℂ) (s : I) : Fin n → ℂ :=
  fun i => (1 - (s : ℝ)) • x i + (s : ℝ) • y i

@[simp] lemma seg_zero (x y : Fin n → ℂ) : seg x y 0 = x := by ext; simp [seg]
@[simp] lemma seg_one (x y : Fin n → ℂ) : seg x y 1 = y := by ext; simp [seg]
@[simp] lemma seg_same (x : Fin n → ℂ) (s : I) : seg x x s = x := by
  funext i
  simp only [seg, ← add_smul, sub_add_cancel, one_smul]

lemma continuous_seg {T : Type*} [TopologicalSpace T] {f g : T → Fin n → ℂ} {s : T → I}
    (hf : Continuous f) (hg : Continuous g) (hs : Continuous s) :
    Continuous fun t => seg (f t) (g t) (s t) := by
  apply continuous_pi
  intro i
  unfold seg
  exact ((continuous_const.sub (continuous_subtype_val.comp hs)).smul
    ((continuous_apply _).comp hf)).add
      ((continuous_subtype_val.comp hs).smul ((continuous_apply _).comp hg))

/-- The permutation may change the order only within real-part ties. -/
def Admits (x : Fin n → ℂ) (p : Perm (Fin n)) : Prop :=
  ∀ ⦃i j⦄, p i < p j → (x i).re ≤ (x j).re

lemma admits_one (x : Unordered n) : Admits x.val 1 := by
  intro i j hij
  exact (ordered_pair x hij).elim (·.le) fun h => h.1.le

lemma Refines.admits (h : Refines x.val y.val p) (hq : Admits y.val q) :
    Admits x.val (q * p) := by
  intro i j hij
  exact le_of_not_gt fun e => (h.1 _ _ e).not_ge (hq hij)

lemma Refines.admits_self (h : Refines x.val y.val p) : Admits x.val p := by
  simpa using h.admits (admits_one y)

lemma Admits.seg {a b : Fin n → ℂ} (ha : Admits a p) (hb : Admits b p) (s : I) :
    Admits (seg a b s) p := by
  intro i j hij
  simp only [PlaneConfiguration.seg, Complex.add_re, Complex.smul_re, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha hij) (sub_nonneg.mpr s.property.2))
    (mul_le_mul_of_nonneg_left (hb hij) s.property.1)

lemma stretch_strict {a : Fin n → ℂ} (ha : Admits a p) {s : I} (hs : s ≠ 0)
    {i j : Fin n} (hij : p i < p j) :
    (seg a ((base n).val ∘ p) s i).re < (seg a ((base n).val ∘ p) s j).re := by
  simp only [seg, Complex.add_re, Complex.smul_re, smul_eq_mul]
  have h : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 (fun he => hs (Subtype.ext he.symm))
  refine add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (ha hij) (sub_nonneg.mpr s.property.2))
    (mul_lt_mul_of_pos_left ?_ h)
  simpa [base] using (show ((p i).val : ℝ) < (p j).val from by exact_mod_cast hij)

lemma stretch_injective {a : Fin n → ℂ} (hi : Injective a) (ha : Admits a p) (s : I) :
    Injective (seg a ((base n).val ∘ p) s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hi
  intro i j h
  rcases lt_trichotomy (p i) (p j) with h' | h' | h'
  · exact ((stretch_strict ha hs h').ne (congrArg Complex.re h)).elim
  · exact p.injective h'
  · exact ((stretch_strict ha hs h').ne (congrArg Complex.re h.symm)).elim

def stretch (x : Unordered n) {p : Perm (Fin n)} (hp : Admits x.val p) : Path x (base n) where
  toFun s := project (seg x.val ((base n).val ∘ p) s)
  continuous_toFun := continuous_project (continuous_seg continuous_const continuous_const continuous_id)
    (stretch_injective (unordered_injective x) hp)
  source' := by simp
  target' := by simp

lemma stretch_apply (hp : Admits x.val p) (s : I) :
    stretch x hp s = project (seg x.val ((base n).val ∘ p) s) := rfl

@[simp] lemma stretch_base (n : ℕ) : stretch (base n) (admits_one _) = Path.refl _ := by
  ext1
  funext t
  rw [stretch_apply]
  change project (seg (base n).val (base n).val t) = _
  rw [seg_same, project_val]
  rfl

end
end CatLib.PlaneConfiguration
