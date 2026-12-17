/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:59:22 +08:00
-/
module

public import CatLib.Modular.WZW.LevelBound

/-! # Level bounds independent of the specialization parameter

The degree bound can be chosen independently of the level of the
quantum group. The highest-root reflection changes the sign of the
level, giving the same bound on both duals. Tensor products add bounds.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {t : DynkinType} {k m n : ℕ} {X Y : t.TypeOneModules k}

/-- The level of every integral weight of the module is at most `m`. -/
def BoundedAbove (X : t.TypeOneModules k) (m : ℕ) : Prop :=
  ∀ i, t.signedLevel (X.obj.p.degree i) ≤ (m : ℤ)

theorem signedLevel_eq (t : DynkinType) (z : t.levelForm.lattice) :
    (t.signedLevel (t.dynkinCoordinates z) : ℝ) =
      (t.rootPairing ℝ).root' (t.base ℝ).highestRoot z := by
  rw [t.highestRoot_apply]
  simp only [signedLevel, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, t.dynkinCoordinates_apply, mul_comm]

namespace BoundedAbove

theorem of_levelBound (h : LevelBound X) : BoundedAbove X k := h

theorem mono (h : BoundedAbove X m) (hm : m ≤ n) : BoundedAbove X n :=
  fun i => (h i).trans (Int.ofNat_le.mpr hm)

theorem of_mono (h : BoundedAbove Y m) (f : X ⟶ Y) [Mono f] : BoundedAbove X m := by
  intro i
  obtain ⟨j,hj⟩ := degree_in_mono f i
  rw [← hj]
  exact h j

theorem of_epi (h : BoundedAbove X m) (f : X ⟶ Y) [Epi f] : BoundedAbove Y m := by
  intro i
  obtain ⟨j,hj⟩ := degree_in_epi f i
  rw [← hj]
  exact h j

theorem extension {S : ShortComplex (t.TypeOneModules k)} (hs : S.ShortExact)
    (h₁ : BoundedAbove S.X₁ m) (h₃ : BoundedAbove S.X₃ m) : BoundedAbove S.X₂ m := by
  intro i
  rcases degree_of_shortExact hs i with ⟨j,hj⟩|⟨j,hj⟩ <;> rw [← hj]
  · exact h₁ j
  · exact h₃ j

theorem tensor (h : BoundedAbove X m) (g : BoundedAbove Y n) :
    BoundedAbove (X ⊗ Y) (m+n) := by
  rintro ⟨i,j⟩
  change t.signedLevel (X.obj.p.degree i + Y.obj.p.degree j) ≤ _
  rw [map_add, Nat.cast_add]
  exact add_le_add (h i) (g j)

theorem neg (h : BoundedAbove X m) (i : X.obj.Index) :
    t.signedLevel (-X.obj.p.degree i) ≤ (m : ℤ) := by
  let P := t.rootPairing ℝ
  let θ := (t.base ℝ).highestRoot
  let s : t.WeylGroup := ⟨P.coreflection θ, Subgroup.subset_closure (Set.mem_range_self θ)⟩
  let z := t.dynkinCoordinates.symm (X.obj.p.degree i)
  obtain ⟨e,he⟩ := t.onLattice_word_exists k X.obj X.property s
  obtain ⟨j,hj⟩ := degree_of_proj X (he i)
    ((map_ne_zero_iff e e.injective).mpr (X.obj.p.basis.ne_zero i))
  have eq : t.signedLevel (X.obj.p.degree j) = t.signedLevel (-X.obj.p.degree i) := by
    rw [hj, map_neg]
    change t.signedLevel (t.dynkinCoordinates (t.onLattice s z)) =
      -t.signedLevel (X.obj.p.degree i)
    conv_rhs => rw [← t.dynkinCoordinates.apply_symm_apply (X.obj.p.degree i)]
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_neg, t.signedLevel_eq, t.signedLevel_eq]
    change P.root' θ (P.coreflection θ z.val) = -P.root' θ z.val
    rw [P.coreflection_apply, map_sub, map_smul, smul_eq_mul,
      P.root'_coroot_eq_pairing, P.pairing_same]
    ring
  rw [← eq]
  exact h j

theorem dual (h : BoundedAbove X m) : BoundedAbove (Xᘁ) m :=
  fun i => h.neg i

theorem leftDual (h : BoundedAbove X m) : BoundedAbove (ᘁX) m :=
  fun i => h.neg i

theorem highest_basis (h : BoundedAbove X m) (i : X.obj.Index)
    (hm : ∀ j, t.height (X.obj.p.degree j) ≤ t.height (X.obj.p.degree i)) :
    ∃ a : Weight t m, a.degree = X.obj.p.degree i ∧
      GradedHighest a.val X.obj (X.obj.p.basis i) := by
  let b := fun j => (X.obj.p.degree i j).toNat
  have hx : X.obj.p.proj (X.obj.p.degree i) (X.obj.p.basis i) = X.obj.p.basis i := by simp
  have hn := X.obj.p.basis.ne_zero i
  have hb : (fun j => (b j : ℤ)) = X.obj.p.degree i :=
    funext fun j => Int.toNat_of_nonneg (dominant_of_height X hx hn hm j)
  have hl : t.level b ≤ m := by
    have e := h i
    rw [← hb, t.signedLevel_cast] at e
    exact_mod_cast e
  let a : Weight t m := ⟨b,hl⟩
  have he : a.degree = X.obj.p.degree i := hb
  exact ⟨a,he,highest_of_degree X a (he.symm ▸ hx) hn (he.symm ▸ hm)⟩

theorem highest [Simple X] (h : BoundedAbove X m) :
    ∃ (a : Weight t m) (x : X.obj.obj.V), GradedHighest a.val X.obj x ∧
      ∀ i, t.height (X.obj.p.degree i) ≤ t.height a.degree := by
  obtain ⟨i,hi⟩ := exists_max_height X (fun e => id_nonzero X ((IsZero.iff_id_eq_zero X).mp e))
  obtain ⟨a,ha,hx⟩ := h.highest_basis i hi
  exact ⟨a,_,hx,by rw [ha]; exact hi⟩

end BoundedAbove
end CatLib.WZW.DynkinType
