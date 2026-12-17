/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:27:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GradedColumn

/-! # Homogeneous kernels of graded free extensions

If the number of columns exceeds the FP dimension, some finite truncation
has nonzero kernel. Projecting a nonzero kernel element onto a suitable
total degree gives a homogeneous relation with simple source. Minimizing
the support across all homogeneous relations makes every coordinate of
the resulting kernel monic. In an algebra with all degrees nonzero, the
columns may be chosen in distinct positive degrees by the pigeonhole
principle. This supplies the kernel step of Proposition 2.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts

namespace GradedColumn
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {Q : ℕ → C} {U : C} {ι : Type*} [Fintype ι] (P : Algebra Q)
    (d : ι → ℕ) (u : ∀ i, 𝟙_ C ⟶ U ⊗ Q (d i)) {D : ℕ} (hd : ∀ i, d i ≤ D)

/-- Projection onto a degree, extended by zero beyond the stage. -/
def proj (Q : ℕ → C) (D n j : ℕ) : stage Q D n ⟶ Q j :=
  if h : j ≤ n*D then biproduct.π (fun i : Fin (n*D+1) => Q i.val) ⟨j, Nat.lt_succ_of_le h⟩ else 0

omit [BraidedCategory C] in
theorem incl_proj (D n j : ℕ) (hj : j ≤ n*D) :
    incl Q D n j hj ≫ proj Q D n j = 𝟙 _ := by
  rw [proj, dite_eq_left hj]
  exact biproduct.ι_π_self _ _

omit [BraidedCategory C] in
theorem incl_proj_ne (D n i j : ℕ) (hi : i ≤ n*D) (hij : i ≠ j) :
    incl Q D n i hi ≫ proj Q D n j = 0 := by
  rw [proj]
  split_ifs with hj
  · exact biproduct.ι_π_ne _ fun h => hij (congrArg Fin.val h)
  · rw [comp_zero]

/-- The degree-`m` part of the homogeneous free extension.
The source in a negative shifted degree contributes the zero map. -/
def toDegree {a : ℕ} (v : 𝟙_ C ⟶ U ⊗ Q a) (m : ℕ) : Q (m-a) ⟶ U ⊗ Q m :=
  if h : a ≤ m then free (P.mul a (m-a)) v ≫ U ◁ eqToHom (congrArg Q (Nat.add_sub_of_le h)) else 0

theorem toDegree_add {a : ℕ} (v : 𝟙_ C ⟶ U ⊗ Q a) (j : ℕ) :
    eqToHom (congrArg Q (show j = a+j-a by omega)) ≫ toDegree P v (a+j) =
      free (P.mul a j) v := by
  rw [toDegree, dite_eq_left (by omega)]
  have aux (k : ℕ) (e : j = k) :
      eqToHom (congrArg Q e) ≫ free (P.mul a k) v ≫
        U ◁ eqToHom (congrArg Q (congrArg (a + ·) e.symm)) = free (P.mul a j) v := by
    subst k
    simp
  exact aux _ (by omega)

/-- Projection to a total degree isolates one shifted source degree. -/
theorem trunc_proj {a : ℕ} (ha : a ≤ D) (v : 𝟙_ C ⟶ U ⊗ Q a) (n m : ℕ) :
    P.trunc ha v n ≫ U ◁ proj Q D (n+1) m = proj Q D n (m-a) ≫ toDegree P v m := by
  apply biproduct.hom_ext'
  intro j
  have hj := Nat.le_of_lt_succ j.isLt
  change incl Q D n j.val hj ≫ _ = incl Q D n j.val hj ≫ _
  rw [P.incl_trunc_assoc, ← whiskerLeft_comp]
  by_cases h : a + j.val = m
  · subst m
    rw [incl_proj, whiskerLeft_id, Category.comp_id, ← Category.assoc]
    have eq (k : ℕ) (e : j.val = k) :
        incl Q D n j.val hj ≫ proj Q D n k = eqToHom (congrArg Q e) := by
      subst k
      exact incl_proj D n _ hj
    rw [eq _ (by omega), toDegree_add]
  · rw [incl_proj_ne D _ _ m _ h, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    by_cases h' : a ≤ m
    · rw [← Category.assoc, incl_proj_ne D _ _ (m-a) _ (by omega), zero_comp]
    · rw [toDegree, dite_eq_right h', comp_zero, comp_zero]

theorem family_proj (n m : ℕ) :
    family P d u hd n ≫ U ◁ proj Q D (n+1) m =
      ∑ i, biproduct.π (fun _ : ι => stage Q D n) i ≫
        proj Q D n (m-d i) ≫ toDegree P (u i) m := by
  let F := fun _ : ι => stage Q D n
  rw [← Category.id_comp (family P d u hd n), ← biproduct.total (f := F)]
  simp only [Preadditive.sum_comp, Category.assoc, family, biproduct.ι_desc_assoc,
    trunc_proj, F]

omit [BraidedCategory C] in
private theorem exists_simple_kernel {A B : C} (f : A ⟶ B) (hf : ¬ Mono f) :
    ∃ (Y : C) (_ : Simple Y) (z : Y ⟶ A), z ≠ 0 ∧ z ≫ f = 0 := by
  by_contra! h
  apply hf
  apply Preadditive.mono_of_cancel_zero
  intro Y g hg
  obtain ⟨n, W, hW, ⟨e⟩⟩ := IsMultifusionCategory.semisimple ℂ Y
  apply (cancel_epi e.inv).mp
  apply biproduct.hom_ext'
  intro j
  rw [comp_zero, comp_zero]
  by_contra hn
  exact h (W j) (hW j) (biproduct.ι W j ≫ e.inv ≫ g) hn (by rw [Category.assoc, Category.assoc, hg,
    comp_zero, comp_zero])

/-- A family exceeding the FP bound has a nonzero homogeneous kernel
element with simple source. -/
theorem exists_relation (hq : ¬ IsZero (Q 0))
    (h : fusionFPDim ℂ U < Fintype.card ι) :
    ∃ (m : ℕ) (Y : C) (_ : Simple Y) (f : ∀ i, Y ⟶ Q (m-d i)),
      (∀ i, m < d i → f i = 0) ∧ (∃ i, f i ≠ 0) ∧
        ∑ i, f i ≫ toDegree P (u i) m = 0 := by
  let D := Finset.univ.sup d
  have hd (i) : d i ≤ D := Finset.le_sup (f := d) (Finset.mem_univ i)
  obtain ⟨n, hn⟩ : ∃ n, ¬ Mono (family P d u hd n) := by
    by_contra! hm
    exact (not_le.mpr h) (card_le_of_trunc P d u hd hq hm)
  obtain ⟨Y, s, z, hz, he⟩ := exists_simple_kernel _ hn
  let F := fun _ : ι => stage Q D n
  let g (i : ι) (j : ℕ) := z ≫ biproduct.π F i ≫ proj Q D n j
  obtain ⟨i, j, hj⟩ : ∃ i j, g i j ≠ 0 := by
    by_contra! zero
    apply hz
    apply biproduct.hom_ext
    intro i
    apply biproduct.hom_ext
    intro j
    have eq := zero i j.val
    have lt := Nat.le_of_lt_succ j.isLt
    rw [zero_comp, zero_comp, Category.assoc]
    unfold g proj at eq
    rw [dite_eq_left lt] at eq
    exact eq
  let m := d i + j
  let f (l : ι) := if d l ≤ m then g l (m-d l) else 0
  refine ⟨m, Y, s, f, fun l hl => ite_eq_right (not_le.mpr hl), ⟨i, ?_⟩, ?_⟩
  · unfold f
    rw [ite_eq_left (show d i ≤ m by unfold m; omega), show m-d i = j by unfold m; omega]
    exact hj
  · have eq := congrArg (fun t => t ≫ U ◁ proj Q D (n+1) m) he
    rw [Category.assoc, family_proj, Preadditive.comp_sum, zero_comp] at eq
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) eq
    by_cases hl : d l ≤ m
    · simp only [f, hl, ite_true, g, F, Category.assoc]
    · simp [f, hl, toDegree]

omit [BraidedCategory C] in
/-- Finitely many simple labels and nonzero components in every degree
give arbitrarily many columns of a fixed simple type. -/
theorem exists_large_columns (hq : ∀ n, ¬ IsZero (Q n)) :
    ∃ (U : C) (_ : Simple U) (h : ℕ) (d : Fin h ↪ ℕ) (u : ∀ i, 𝟙_ C ⟶ U ⊗ Q (d i)),
      fusionFPDim ℂ U < h ∧ (∀ i, 0 < d i) ∧ (∀ i, u i ≠ 0) := by
  let := SimpleClass.fintype ℂ C
  have ex (n : ℕ) : ∃ s : SimpleClass C, ∃ f : s.rep ⟶ Q (n+1), f ≠ 0 := by
    have h := one_le_fusionFPDim_of_nonzero ℂ _ (hq (n+1))
    rw [fusionFPDim_sum_simples] at h
    by_contra! h0
    have zero (i : SimpleClass C) : Module.finrank ℂ (i.rep ⟶ Q (n+1)) = 0 := by
      let : Subsingleton (i.rep ⟶ Q (n+1)) := ⟨fun f g => (h0 i f).trans (h0 i g).symm⟩
      exact Module.finrank_zero_of_subsingleton
    simp [zero] at h
    exact (not_le.mpr zero_lt_one) h
  choose s f hf using ex
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber s
  let U := (ᘁi.rep : C)
  have ss := IsMultifusionCategory.semisimple (C := C) (k := ℂ)
  let : Simple U := (simple_duals_of_semisimple ℂ i.rep (ss _) (ss _)).1
  obtain ⟨h, hh⟩ := exists_nat_gt (fusionFPDim ℂ U)
  let e := Infinite.natEmbedding (s ⁻¹' {i})
  let d : Fin h ↪ ℕ :=
    ⟨fun j => (e j).val + 1, fun a b eq =>
      Fin.ext (e.injective (Subtype.ext (Nat.succ.inj eq)))⟩
  have col (j : Fin h) : ∃ w : 𝟙_ C ⟶ U ⊗ Q (d j), w ≠ 0 := by
    let m := (e j).val
    have he : s m = i := (e j).property
    let a := tensorLeftAdjunction U i.rep
    let r : i.rep ⊗ 𝟙_ C ≅ (s m).rep := ρ_ i.rep ≪≫ eqToIso (congrArg SimpleClass.rep he.symm)
    refine ⟨a.homEquiv _ _ (r.hom ≫ f m), ?_⟩
    intro hz
    have hzero := (a.homEquiv _ _).injective (hz.trans (a.homAddEquiv_zero _ _).symm)
    exact hf m ((cancel_epi r.hom).mp (hzero.trans (comp_zero ..).symm))
  choose u hu using col
  exact ⟨U, inferInstance, h, d, u, hh, fun _ => Nat.succ_pos _, hu⟩

/-- A homogeneous kernel element, with zero in negative shifted degrees. -/
def Relation (m : ℕ) (Y : C) (f : ∀ i, Y ⟶ Q (m-d i)) : Prop :=
  (∀ i, m < d i → f i = 0) ∧ ∑ i, f i ≫ toDegree P (u i) m = 0

/-- A nonzero relation supported on the indicated subfamily. -/
def HasRelation (S : Finset ι) : Prop :=
  ∃ (m : ℕ) (Y : C) (f : ∀ i, Y ⟶ Q (m-d i)),
    Relation P d u m Y f ∧ (∀ i, i ∉ S → f i = 0) ∧ ∃ i, f i ≠ 0

/-- Minimality refers to the support, allowing both degree and source to vary. -/
def Minimal (S : Finset ι) : Prop :=
  HasRelation P d u S ∧ ∀ T, T ⊂ S → ¬ HasRelation P d u T

theorem exists_minimal (hq : ¬ IsZero (Q 0)) (h : fusionFPDim ℂ U < Fintype.card ι) :
    ∃ S : Finset ι, Minimal P d u S := by
  let F := Finset.univ.filter (HasRelation P d u)
  have hF : F.Nonempty := by
    obtain ⟨m, Y, _, f, hf, hn, he⟩ := exists_relation P d u hq h
    exact ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      m, Y, f, ⟨hf, he⟩, fun i h => (h (Finset.mem_univ _)).elim, hn⟩⟩
  obtain ⟨S, hS, minS⟩ := Finset.exists_min_image F Finset.card hF
  refine ⟨S, (Finset.mem_filter.mp hS).2, fun T ht hT => ?_⟩
  exact (not_le.mpr (Finset.card_lt_card ht)) (minS T
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩))

variable {P d u}

/-- Every coordinate in the minimal support detects vanishing of a relation. -/
theorem Minimal.detect {S : Finset ι} (h : Minimal P d u S)
    {m : ℕ} {Y : C} {f : ∀ i, Y ⟶ Q (m-d i)} (hf : Relation P d u m Y f)
    (hs : ∀ i, i ∉ S → f i = 0) {i : ι} (hi : i ∈ S) (hz : f i = 0) :
    ∀ j, f j = 0 := by
  intro j
  by_contra hj
  apply h.2 (S.erase i) (Finset.erase_ssubset hi)
  refine ⟨m, Y, f, hf, fun l hl => ?_, j, hj⟩
  by_cases e : l = i
  · subst l; exact hz
  · exact hs l (fun h' => hl (Finset.mem_erase.mpr ⟨e, h'⟩))

/-- In the infinite case there is a minimally dependent subfamily of
nonzero columns in distinct positive degrees. -/
theorem exists_obstruction (P : Algebra Q) (hq : ∀ n, ¬ IsZero (Q n)) :
    ∃ (U : C) (_ : Simple U) (h : ℕ) (d : Fin h ↪ ℕ) (u : ∀ i, 𝟙_ C ⟶ U ⊗ Q (d i)),
      fusionFPDim ℂ U < h ∧ (∀ i, 0 < d i) ∧ (∀ i, u i ≠ 0) ∧
        ∃ S : Finset (Fin h), Minimal P d u S := by
  obtain ⟨U, s, h, d, u, hh, hd, hu⟩ := exists_large_columns hq
  exact ⟨U, s, h, d, u, hh, hd, hu, exists_minimal P d u (hq 0) (by simpa using hh)⟩

/-- The coordinate projections of the minimal kernel are monomorphisms. -/
theorem Minimal.coord_mono {S : Finset ι} (h : Minimal P d u S)
    {m : ℕ} {Y : C} {f : ∀ i, Y ⟶ Q (m-d i)} (hf : Relation P d u m Y f)
    (hs : ∀ i, i ∉ S → f i = 0)
    (joint : ∀ (Z : C) (z : Z ⟶ Y), (∀ i, z ≫ f i = 0) → z = 0)
    {i : ι} (hi : i ∈ S) : Mono (f i) := by
  apply Preadditive.mono_of_cancel_zero
  intro Z z hz
  apply joint Z z
  have rel : Relation P d u m Z (fun j => z ≫ f j) := by
    refine ⟨fun j hj => by simp [hf.1 j hj], ?_⟩
    simp only [Category.assoc, ← Preadditive.comp_sum, hf.2, comp_zero]
  exact h.detect rel (fun j hj => by simp [hs j hj]) hi hz

end GradedColumn

namespace BraidCoinvariants
open GradedColumn
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)
local notation "Q" => positiveQuotient ℂ X

/-- The kernel alternative for the actual quotient by positive invariants. -/
theorem infinite_obstruction (hq : ∀ n, ¬ IsZero (Q n)) :
    ∃ (U : C) (_ : Simple U) (h : ℕ) (d : Fin h ↪ ℕ) (u : ∀ i, 𝟙_ C ⟶ U ⊗ Q (d i)),
      fusionFPDim ℂ U < h ∧ (∀ i, 0 < d i) ∧ (∀ i, u i ≠ 0) ∧
        ∃ S : Finset (Fin h), Minimal (positive ℂ X) d u S :=
  exists_obstruction (positive ℂ X) hq
end BraidCoinvariants

end CatLib.Frobenius
