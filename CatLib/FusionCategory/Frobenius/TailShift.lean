/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:32:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HomogeneousKernel
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Periodicity of the tail in Proposition 2.3

The hypothesis `GeneratesTails` says that the graded right ideal generated
by any nonzero homogeneous map contains all sufficiently large degrees.
It is intended for the just-infinite quotient in the manuscript.

A single column has monic free extension under this hypothesis. Hence at
least two terms occur in a minimal homogeneous relation. After multiplying
that relation by each homogeneous piece on the right, all its coordinates
still have the same kernel. Two such coordinates are eventually epic, so
they induce isomorphisms of the corresponding tails. Associativity gives
right linearity and the braiding gives left linearity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace GradedColumn
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
  {Q : ℕ → C} {Y U : C} {a j m : ℕ} (P : Algebra Q)

/-- Each nonzero homogeneous map generates an ideal containing a tail. -/
def GeneratesTails : Prop :=
  ∀ {X : C} {d : ℕ} (f : X ⟶ Q d), f ≠ 0 → ∃ N : ℕ, ∀ r ≥ N, Epi (f ▷ Q r ≫ P.mul d r)

/-- Right multiplication of a map by the entire degree-`r` piece. -/
def times (f : Y ⟶ Q j) (r : ℕ) : Y ⊗ Q r ⟶ Q (j+r) := f ▷ Q r ≫ P.mul j r

theorem times_assoc (f : Y ⟶ Q j) (r s : ℕ) :
    times P (times P f r) s ≫ eqToHom (congrArg Q (Nat.add_assoc j r s)) =
      (α_ Y (Q r) (Q s)).hom ≫ Y ◁ P.mul r s ≫ times P f (r+s) := by
  unfold times
  rw [comp_whiskerRight, Category.assoc, Category.assoc, P.assoc, associator_naturality_left_assoc,
    whisker_exchange_assoc]

theorem free_assoc (v : 𝟙_ C ⟶ U ⊗ Q a) (j r : ℕ) :
    extend (P.mul (a+j) r ≫ eqToHom (congrArg Q (Nat.add_assoc a j r))) (free (P.mul a j) v) =
      P.mul j r ≫ free (P.mul a (j+r)) v := by
  rw [free, extend_extend (P.mul a j) (P.mul j r) (P.mul a (j+r)) _ (P.assoc a j r)]
  have eq : extend (P.mul j r) (λ_ (Q j)).inv = P.mul j r ≫ (λ_ _).inv := by
    unfold extend
    monoidal
  rw [eq, Category.assoc]
  rfl

omit [BraidedCategory C] in
/-- Taking the mate of an extended column gives multiplication by its mate. -/
theorem mate_extend {A D E : C} (v : 𝟙_ C ⟶ U ⊗ A) (t : A ⊗ E ⟶ D) :
    (tensorLeftHomEquiv _ U (Uᘁ : C) A).symm v ▷ E ≫ t =
      (α_ (Uᘁ : C) (𝟙_ C) E).hom ≫
        (tensorLeftHomEquiv _ U (Uᘁ : C) D).symm (extend t v) := by
  have he : (tensorLeftHomEquiv _ U (Uᘁ : C) D).symm
      (((v ⊗ₘ 𝟙 E) ≫ (α_ U A E).hom) ≫ U ◁ t) =
    (tensorLeftHomEquiv _ U (Uᘁ : C) (A ⊗ E)).symm
      ((v ⊗ₘ 𝟙 E) ≫ (α_ U A E).hom) ≫ t := by
      rw [Equiv.symm_apply_eq, tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply]
  rw [tensorLeftHomEquiv_tensor, tensorHom_id, tensorHom_id, Category.assoc, Category.assoc] at he
  rw [extend, he, Iso.hom_inv_id_assoc]

/-- A kernel element would kill a tail. The mate of the column generates
a tail, contradicting nonvanishing in large degrees. -/
theorem free_mono (tails : GeneratesTails P) (hq : ∀ n, ¬ IsZero (Q n))
    (v : 𝟙_ C ⟶ U ⊗ Q a) (hv : v ≠ 0) (j : ℕ) : Mono (free (P.mul a j) v) := by
  apply Preadditive.mono_of_cancel_zero
  intro Y f hf
  by_contra nz
  let w := (tensorLeftHomEquiv _ U (Uᘁ : C) (Q a)).symm v
  have wn : w ≠ 0 := by
    intro hw
    apply hv
    have eq : (tensorLeftHomEquiv _ U (Uᘁ : C) (Q a)) w = v := Equiv.apply_symm_apply _ _
    rw [← eq, hw]
    simp [tensorLeftHomEquiv]
  obtain ⟨l, hl⟩ := tails f nz
  obtain ⟨k, hk⟩ := tails w wn
  let r := l + k
  have epi : Epi (f ▷ Q r ≫ P.mul j r) := hl r (by unfold r; omega)
  have hz : free (P.mul a (j+r)) v = 0 := by
    apply (cancel_epi (f ▷ Q r ≫ P.mul j r)).mp
    rw [comp_zero, Category.assoc, ← free_assoc, extend, ← Category.assoc, ← comp_whiskerRight,
      hf, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  have he : extend (P.mul a (j+r)) v = 0 := by
    apply (cancel_epi (λ_ (Q (j+r))).inv).mp
    rw [comp_zero]
    exact hz
  have epi' : Epi (w ▷ Q (j+r) ≫ P.mul a (j+r)) := hk (j+r) (by unfold r; omega)
  apply hq (a+(j+r))
  apply IsZero.of_epi_eq_zero (w ▷ Q (j+r) ≫ P.mul a (j+r))
  rw [show w = _ from rfl, mate_extend, he]
  simp [tensorLeftHomEquiv]

theorem toDegree_mono (tails : GeneratesTails P) (hq : ∀ n, ¬ IsZero (Q n))
    (v : 𝟙_ C ⟶ U ⊗ Q a) (hv : v ≠ 0) (hm : a ≤ m) : Mono (toDegree P v m) := by
  rw [toDegree, dite_eq_left hm]
  let := free_mono P tails hq v hv (m-a)
  infer_instance

theorem toDegree_total (v : 𝟙_ C ⟶ U ⊗ Q a) (e : a+j = m) :
    eqToHom (congrArg Q (show j = m-a by omega)) ≫ toDegree P v m =
      free (P.mul a j) v ≫ U ◁ eqToHom (congrArg Q e) := by
  subst m
  rw [toDegree_add]
  simp

theorem shifted_free (v : 𝟙_ C ⟶ U ⊗ Q a) (f : Y ⟶ Q j) (e : a+j = m) (r : ℕ) :
    times P f r ≫ eqToHom (congrArg Q (show j+r = m+r-a by omega)) ≫ toDegree P v (m+r) =
      extend (P.mul m r)
        (f ≫ eqToHom (congrArg Q (show j = m-a by omega)) ≫ toDegree P v m) := by
  subst m
  rw [toDegree_add, toDegree_total P v (Nat.add_assoc a j r).symm, times, Category.assoc,
    ← Category.assoc (P.mul j r), ← free_assoc]
  simp only [extend, comp_whiskerRight, Category.assoc,
    ← whiskerLeft_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The degree shift of a homogeneous kernel coordinate under right multiplication. -/
def shift (m a r : ℕ) (f : Y ⟶ Q (m-a)) : Y ⊗ Q r ⟶ Q (m+r-a) :=
  if h : a ≤ m then times P f r ≫ eqToHom (congrArg Q (show m-a+r = m+r-a by omega)) else 0

theorem shift_zero (m a r : ℕ) :
    shift P m a r (0 : Y ⟶ Q (m-a)) = 0 := by
  unfold shift
  split <;> simp [times]

theorem shift_toDegree (v : 𝟙_ C ⟶ U ⊗ Q a) (f : Y ⟶ Q (m-a)) (r : ℕ) :
    shift P m a r f ≫ toDegree P v (m+r) =
      extend (P.mul m r) (f ≫ toDegree P v m) := by
  unfold shift
  split_ifs with hm
  · rw [Category.assoc, shifted_free P v _ (Nat.add_sub_of_le hm), eqToHom_refl, Category.id_comp]
  · rw [zero_comp, toDegree, dite_eq_right hm, comp_zero]
    simp [extend]

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {u : ∀ i, 𝟙_ C ⟶ U ⊗ Q (d i)}
    {P} {S : Finset ι} {f : ∀ i, Y ⟶ Q (m-d i)}

/-- Homogeneous relations are preserved by right multiplication. -/
theorem Relation.shifted (hf : Relation P d u m Y f) (r : ℕ) :
    Relation P d u (m+r) (Y ⊗ Q r) (fun i => shift P m (d i) r (f i)) := by
  constructor
  · intro i hi
    simp [hf.1 i (by omega), shift_zero]
  · simp only [shift_toDegree, extend, ← Preadditive.sum_comp,
      ← sum_whiskerRight, hf.2, MonoidalPreadditive.zero_whiskerRight, zero_comp]

theorem Relation.precomp (hf : Relation P d u m Y f) {W : C} (z : W ⟶ Y) :
    Relation P d u m W (fun i => z ≫ f i) := by
  refine ⟨fun i hi => by simp [hf.1 i hi], ?_⟩
  simp only [Category.assoc, ← Preadditive.comp_sum, hf.2, comp_zero]

/-- Every coordinate of the minimal support detects the kernel after
multiplying the original relation by an entire homogeneous component. -/
theorem Minimal.kernel_le (h : Minimal P d u S) (hf : Relation P d u m Y f)
    (hs : ∀ i, i ∉ S → f i = 0) {i j : ι} (hi : i ∈ S) (hj : d j ≤ m)
    (r : ℕ) {W : C} (z : W ⟶ Y ⊗ Q r) (hz : z ≫ times P (f i) r = 0) :
    z ≫ times P (f j) r = 0 := by
  have rel := (hf.shifted r).precomp z
  have eq : z ≫ shift P m (d j) r (f j) = 0 := by
    apply h.detect rel _ hi _ j
    · intro k hk
      simp [hs k hk, shift_zero]
    · simp only [shift]
      split
      · rw [← Category.assoc, hz, zero_comp]
      · rw [comp_zero]
  rw [shift, dite_eq_left hj, ← Category.assoc] at eq
  exact (cancel_mono _).mp (eq.trans (zero_comp ..).symm)

/-- A nonzero relation has at least two nonzero coordinates. -/
theorem Relation.pair (hf : Relation P d u m Y f)
    (hq : ∀ n, ¬ IsZero (Q n)) (tails : GeneratesTails P)
    (hu : ∀ i, u i ≠ 0) {i : ι} (hi : f i ≠ 0) :
    ∃ j, j ≠ i ∧ f j ≠ 0 := by
  by_contra! hs
  have le : d i ≤ m := le_of_not_gt fun he => hi (hf.1 i he)
  let := toDegree_mono P tails hq (u i) (hu i) le
  have eq := hf.2
  rw [Finset.sum_eq_single i] at eq
  · exact hi ((cancel_mono (toDegree P (u i) m)).mp (eq.trans (zero_comp ..).symm))
  · intro j _ hj
    rw [hs j hj, zero_comp]
  · simp

omit [BraidedCategory C] in
private theorem epi_compare {L M N : C} (p : L ⟶ M) (q : L ⟶ N) [Epi p]
    (ker : ∀ {W : C} (z : W ⟶ L), z ≫ p = 0 → z ≫ q = 0) :
    ∃ t : M ⟶ N, p ≫ t = q := by
  let := FusionCategory.projective ℂ M
  let w := Projective.factorThru (𝟙 M) p
  have hw : w ≫ p = 𝟙 M := Projective.factorThru_comp _ _
  refine ⟨w ≫ q, ?_⟩
  have eq := ker (p ≫ w - 𝟙 L) (by rw [Preadditive.sub_comp, Category.assoc, hw,
    Category.comp_id, Category.id_comp, sub_self])
  rw [Preadditive.sub_comp, Category.assoc, Category.id_comp, sub_eq_zero] at eq
  exact eq

omit [BraidedCategory C] in
private theorem epi_iso {L M N : C} (p : L ⟶ M) (q : L ⟶ N) [Epi p] [Epi q]
    (ker : ∀ {W : C} (z : W ⟶ L), z ≫ p = 0 ↔ z ≫ q = 0) :
    ∃ t : M ≅ N, p ≫ t.hom = q := by
  obtain ⟨t, ht⟩ := epi_compare p q fun z => (ker z).mp
  obtain ⟨s, hs⟩ := epi_compare q p fun z => (ker z).mpr
  refine ⟨⟨t, s, ?_, ?_⟩, ht⟩
  · apply (cancel_epi p).mp
    rw [← Category.assoc, ht, hs, Category.comp_id]
  · apply (cancel_epi q).mp
    rw [← Category.assoc, hs, ht, Category.comp_id]

/-- A right-linear identification between two tails with different starting indices. -/
structure OffsetIso (P : Algebra Q) (a b N : ℕ) where
  app (r : ℕ) (hr : N ≤ r) : Q (a+r) ≅ Q (b+r)
  right (r : ℕ) (hr : N ≤ r) (s : ℕ) :
    (app r hr).hom ▷ Q s ≫ P.mul (b+r) s ≫ eqToHom (congrArg Q (Nat.add_assoc b r s)) =
      P.mul (a+r) s ≫ eqToHom (congrArg Q (Nat.add_assoc a r s)) ≫
        (app (r+s) (by omega)).hom

/-- Eventually epic coordinates with the same kernel identify their images. -/
theorem Minimal.offset (h : Minimal P d u S) (hf : Relation P d u m Y f)
    (hs : ∀ i, i ∉ S → f i = 0) (tails : GeneratesTails P)
    {i j : ι} (hi : f i ≠ 0) (hj : f j ≠ 0) :
    ∃ N : ℕ, Nonempty (OffsetIso P (m-d i) (m-d j) N) := by
  have si : i ∈ S := Classical.byContradiction fun e => hi (hs i e)
  have sj : j ∈ S := Classical.byContradiction fun e => hj (hs j e)
  have li : d i ≤ m := le_of_not_gt fun e => hi (hf.1 i e)
  have lj : d j ≤ m := le_of_not_gt fun e => hj (hf.1 j e)
  obtain ⟨M, hm⟩ := tails (f i) hi
  obtain ⟨K, hk⟩ := tails (f j) hj
  let N := M+K
  have ep (r : ℕ) (hr : N ≤ r) : Epi (times P (f i) r) := hm r (by unfold N at hr; omega)
  have eq (r : ℕ) (hr : N ≤ r) : Epi (times P (f j) r) := hk r (by unfold N at hr; omega)
  have iso (r : ℕ) (hr : N ≤ r) :
      ∃ t : Q (m-d i+r) ≅ Q (m-d j+r), times P (f i) r ≫ t.hom = times P (f j) r := by
    let := ep r hr
    let := eq r hr
    exact epi_iso _ _ fun z => ⟨h.kernel_le hf hs si lj r z, h.kernel_le hf hs sj li r z⟩
  choose t ht using iso
  refine ⟨N, ⟨⟨t, ?_⟩⟩⟩
  intro r hr s
  let := ep r hr
  let := FusionCategory.projective ℂ (Q (m-d i+r))
  let : IsSplitEpi (times P (f i) r) := IsSplitEpi.mk'
    ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp ..⟩
  have : Epi (times P (f i) r ▷ Q s) :=
    inferInstanceAs (Epi ((tensorRight (Q s)).map (times P (f i) r)))
  apply (cancel_epi (times P (f i) r ▷ Q s)).mp
  rw [← comp_whiskerRight_assoc, ht, ← Category.assoc, ← Category.assoc _ (P.mul _ _)]
  change times P (times P (f j) r) s ≫ _ = times P (times P (f i) r) s ≫ _ ≫ _
  rw [times_assoc, ← Category.assoc (times P (times P (f i) r) s), times_assoc, Category.assoc,
    Category.assoc, ht]

/-- A homogeneous right-module isomorphism of tails of shift degree `h`. -/
structure TailShift (P : Algebra Q) (t h : ℕ) where
  app (n : ℕ) (hn : t ≤ n) : Q n ≅ Q (n+h)
  right (n : ℕ) (hn : t ≤ n) (s : ℕ) :
    (app n hn).hom ▷ Q s ≫ P.mul (n+h) s =
      P.mul n s ≫ (app (n+s) (by omega)).hom ≫
        eqToHom (congrArg Q (show n+s+h = n+h+s by omega))

namespace OffsetIso

variable {b N : ℕ} (T : OffsetIso P a b N)

def adjusted (n : ℕ) (hn : a+N+1 ≤ n) (lt : a < b) : Q n ≅ Q (n+(b-a)) :=
  eqToIso (congrArg Q (show n = a+(n-a) by omega)) ≪≫ T.app (n-a) (by omega) ≪≫
    eqToIso (congrArg Q (show b+(n-a) = n+(b-a) by omega))

theorem adjusted_eq (lt : a < b) (n r : ℕ) (hn : a+N+1 ≤ n) (e : a+r = n) :
    (T.adjusted n hn lt).hom =
      eqToHom (congrArg Q e.symm) ≫ (T.app r (by omega)).hom ≫
        eqToHom (congrArg Q (show b+r = n+(b-a) by omega)) := by
  have aux (i : ℕ) (hi : i = r) :
      eqToHom (congrArg Q (show n = a+i by omega)) ≫ (T.app i (by omega)).hom ≫
        eqToHom (congrArg Q (show b+i = n+(b-a) by omega)) =
      eqToHom (congrArg Q e.symm) ≫ (T.app r (by omega)).hom ≫
        eqToHom (congrArg Q (show b+r = n+(b-a) by omega)) := by subst i; rfl
  exact aux (n-a) (by omega)

/-- Reindex two offsets by a single positive degree shift. -/
def toTail (lt : a < b) : TailShift P (a+N+1) (b-a) where
  app n hn := T.adjusted n hn lt
  right n hn s := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ n by omega)
    have cast (i j : ℕ) (e : i = j) :
        eqToHom (congrArg Q e) ▷ Q s ≫ P.mul j s =
          P.mul i s ≫ eqToHom (congrArg Q (congrArg (· + s) e)) := by
      subst j
      simp
    rw [T.adjusted_eq lt _ r _ rfl, T.adjusted_eq lt _ (r+s) _ (by omega),
      eqToHom_refl, Category.id_comp, comp_whiskerRight, Category.assoc,
      cast _ _ (show b+r = a+r+(b-a) by omega)]
    have e := (reassoc_of% (T.right r (by omega) s))
      (eqToHom (congrArg Q (show b+(r+s) = a+r+(b-a)+s by omega)))
    simpa only [Category.assoc, eqToHom_trans] using e

end OffsetIso

/-- A right-linear shift also respects left multiplication. -/
theorem TailShift.left {t h : ℕ} (T : TailShift P t h) (n : ℕ) (hn : t ≤ n) (s : ℕ) :
    Q s ◁ (T.app n hn).hom ≫ P.mul s (n+h) =
      P.mul s n ≫ (T.app (s+n) (by omega)).hom ≫
        eqToHom (congrArg Q (Nat.add_assoc s n h)) := by
  have cast (i j : ℕ) (e : i = j) (hi : t ≤ i) :
      eqToHom (congrArg Q e) ≫ (T.app j (by omega)).hom =
        (T.app i hi).hom ≫ eqToHom (congrArg Q (congrArg (· + h) e)) := by
    subst j
    simp
  apply (cancel_epi (β_ (Q n) (Q s)).hom).mp
  rw [← braiding_naturality_left_assoc, P.braid, reassoc_of% (P.braid n s),
    ← Category.assoc, T.right, reassoc_of% (cast _ _ (Nat.add_comm n s) (by omega))]
  simp only [Category.assoc, eqToHom_trans]

/-- The periodicity step of Proposition 2.3, conditional on tail generation. -/
theorem exists_tailShift (P : Algebra Q) (hq : ∀ n, ¬ IsZero (Q n))
    (tails : GeneratesTails P) :
    ∃ t h : ℕ, 0 < t ∧ 0 < h ∧ Nonempty (TailShift P t h) := by
  obtain ⟨U, _, l, d, u, _, _, hu, S, hS⟩ := exists_obstruction P hq
  obtain ⟨m, Y, f, hf, hs, i, hi⟩ := hS.1
  obtain ⟨j, ne, hj⟩ := hf.pair hq tails hu hi
  have li : d i ≤ m := le_of_not_gt fun e => hi (hf.1 i e)
  have lj : d j ≤ m := le_of_not_gt fun e => hj (hf.1 j e)
  have diff := d.injective.ne ne
  rcases lt_or_gt_of_ne (show m - d i ≠ m - d j by omega) with h | h
  · obtain ⟨N, ⟨T⟩⟩ := hS.offset hf hs tails hi hj
    exact ⟨_, _, Nat.succ_pos _, Nat.sub_pos_of_lt h, ⟨T.toTail h⟩⟩
  · obtain ⟨N, ⟨T⟩⟩ := hS.offset hf hs tails hj hi
    exact ⟨_, _, Nat.succ_pos _, Nat.sub_pos_of_lt h, ⟨T.toTail h⟩⟩

end GradedColumn

end CatLib.Frobenius
