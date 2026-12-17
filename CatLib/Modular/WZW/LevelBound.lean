/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:46:19 +08:00
-/
module

public import CatLib.Modular.WZW.MaximalHeight
public import CatLib.Modular.WZW.CharacterWeights

/-! # Classification in the bounded range

A type-one object is level-bounded when every integral weight has level
at most the WZW level. This condition passes to subobjects, quotients
and extensions. At maximum height the dominance of the weight places
it in the closed alcove. Hence the simple objects in this range are
precisely the designated alcove modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory Limits QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ}

namespace DynkinType
variable {X Y : t.TypeOneModules k}
local notation "F" => TypeOne.forget (t.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (t.restricted k)

/-- An intertwiner commutes with every integral degree projector. -/
theorem proj_map (f : X ⟶ Y) (d : Fin t.rank → ℤ) (x : X.obj.obj.V) :
    Y.obj.p.proj d (f.hom.val.hom.hom x) = f.hom.val.hom.hom (X.obj.p.proj d x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (WeightModule.comm f.hom d)) x

theorem degree_in_mono (f : X ⟶ Y) [Mono f] (i : X.obj.Index) :
    ∃ j, Y.obj.p.degree j = X.obj.p.degree i := by
  have hi : Function.Injective f.hom.val.hom.hom :=
    (ModuleCat.mono_iff_injective ((F).map f)).mp inferInstance
  refine degree_of_proj Y (x := f.hom.val.hom.hom (X.obj.p.basis i)) ?_ ?_
  · rw [proj_map, WeightBasis.proj_basis, ite_eq_left rfl]
  · exact fun e => X.obj.p.basis.ne_zero i (hi (e.trans (map_zero _).symm))

theorem degree_in_epi (f : X ⟶ Y) [Epi f] (i : Y.obj.Index) :
    ∃ j, X.obj.p.degree j = Y.obj.p.degree i := by
  have hs : Function.Surjective f.hom.val.hom.hom :=
    (ModuleCat.epi_iff_surjective ((F).map f)).mp inferInstance
  obtain ⟨x,hx⟩ := hs (Y.obj.p.basis i)
  let d := Y.obj.p.degree i
  refine degree_of_proj X (d := d) (x := X.obj.p.proj d x) ?_ ?_
  · have e := X.obj.p.projectors.apply_of_mem (b := d) (x := X.obj.p.proj d x) ⟨x,rfl⟩ d
    rw [ite_eq_left rfl] at e
    exact e
  · intro e
    have g := proj_map f d x
    rw [hx, WeightBasis.proj_basis, ite_eq_left rfl, e, map_zero] at g
    exact Y.obj.p.basis.ne_zero i g

/-- Every degree in the middle term occurs in at least one end term. -/
theorem degree_of_shortExact {S : ShortComplex (t.TypeOneModules k)} (hs : S.ShortExact)
    (i : S.X₂.obj.Index) :
    (∃ j, S.X₁.obj.p.degree j = S.X₂.obj.p.degree i) ∨
      (∃ j, S.X₃.obj.p.degree j = S.X₂.obj.p.degree i) := by
  let y := S.X₂.obj.p.basis i
  let d := S.X₂.obj.p.degree i
  have hy : S.X₂.obj.p.proj d y = y := by simp [d,y]
  by_cases h : S.g.hom.val.hom.hom y = 0
  · left
    have he := hs.map_of_exact (F)
    have ex : Function.Exact S.f.hom.val.hom.hom S.g.hom.val.hom.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he.exact
    obtain ⟨x,hx⟩ := (ex y).mp h
    have hi : Function.Injective S.f.hom.val.hom.hom := he.moduleCat_injective_f
    refine degree_of_proj S.X₁ (d := d) (x := x) (hi ?_) ?_
    · rw [← proj_map, hx, hy]
    · rintro rfl
      rw [map_zero] at hx
      exact S.X₂.obj.p.basis.ne_zero i hx.symm
  · right
    exact degree_of_proj S.X₃ (d := d) (by rw [proj_map,hy]) h

/-- All basis degrees lie on or below the (unshifted) level hyperplane. -/
def LevelBound (X : t.TypeOneModules k) : Prop :=
  ∀ i, t.signedLevel (X.obj.p.degree i) ≤ (k : ℤ)

namespace LevelBound

theorem of_mono (h : LevelBound Y) (f : X ⟶ Y) [Mono f] : LevelBound X := by
  intro i
  obtain ⟨j,hj⟩ := degree_in_mono f i
  rw [← hj]
  exact h j

theorem of_epi (h : LevelBound X) (f : X ⟶ Y) [Epi f] : LevelBound Y := by
  intro i
  obtain ⟨j,hj⟩ := degree_in_epi f i
  rw [← hj]
  exact h j

theorem extension {S : ShortComplex (t.TypeOneModules k)} (hs : S.ShortExact)
    (h₁ : LevelBound S.X₁) (h₃ : LevelBound S.X₃) : LevelBound S.X₂ := by
  intro i
  rcases degree_of_shortExact hs i with ⟨j,hj⟩|⟨j,hj⟩ <;> rw [← hj]
  · exact h₁ j
  · exact h₃ j

theorem of_proj (h : LevelBound X) {d : Fin t.rank → ℤ} {x : X.obj.obj.V}
    (hx : X.obj.p.proj d x = x) (hn : x ≠ 0) : t.signedLevel d ≤ (k : ℤ) := by
  obtain ⟨i,rfl⟩ := degree_of_proj X hx hn
  exact h i

theorem highest (h : LevelBound X) {d : Fin t.rank → ℤ} {x : X.obj.obj.V}
    (hx : X.obj.p.proj d x = x) (hn : x ≠ 0)
    (hm : ∀ i, t.height (X.obj.p.degree i) ≤ t.height d) :
    ∃ a : Weight t k, a.degree = d ∧ GradedHighest a.val X.obj x := by
  let b := fun i => (d i).toNat
  have hb : (fun i => (b i : ℤ)) = d :=
    funext fun i => Int.toNat_of_nonneg (dominant_of_height X hx hn hm i)
  have hl : t.level b ≤ k := by
    have e := h.of_proj hx hn
    rw [← hb, t.signedLevel_cast] at e
    exact_mod_cast e
  let a : Weight t k := ⟨b,hl⟩
  have he : a.degree = d := hb
  exact ⟨a,he,highest_of_degree X a (he.symm ▸ hx) hn (he.symm ▸ hm)⟩

theorem highest_basis (h : LevelBound X) (i : X.obj.Index)
    (hm : ∀ j, t.height (X.obj.p.degree j) ≤ t.height (X.obj.p.degree i)) :
    ∃ a : Weight t k, a.degree = X.obj.p.degree i ∧
      GradedHighest a.val X.obj (X.obj.p.basis i) :=
  h.highest (by simp) (X.obj.p.basis.ne_zero i) hm

/-- A simple type-one module in the level range is the distinguished alcove module. -/
theorem simple (h : LevelBound X) [Simple X] : ∃ a : Weight t k, Nonempty (X ≅ a.integrableModule) := by
  obtain ⟨i,hi⟩ := exists_max_height X (fun e => id_nonzero X ((IsZero.iff_id_eq_zero X).mp e))
  obtain ⟨a,_,hx⟩ := h.highest_basis i hi
  let : Simple X.obj := simple_underlying X
  exact ⟨a,⟨(typeOne (t.quantumDatum k)).isoMk (a.simpleIso a.realizable hx).symm⟩⟩

end LevelBound
end DynkinType

theorem Weight.integrable_level (a : Weight t k) (i : a.integrableModule.obj.Index) :
    t.signedLevel (a.integrableModule.obj.p.degree i) ≤ (t.level a.val : ℤ) := by
  rw [← t.signedLevel_cast]
  exact a.level_bound a.alcoveVector_highest (b := a.alcoveModule.p.degree i)
    (by simp) (a.alcoveModule.p.basis.ne_zero i)

theorem Weight.levelBound (a : Weight t k) : DynkinType.LevelBound a.integrableModule :=
  fun i => (a.integrable_level i).trans (Int.ofNat_le.mpr a.property)

namespace DynkinType.LevelBound

theorem tensor_of_bounds {X Y : t.TypeOneModules k} {r s : ℤ}
    (hx : ∀ i, t.signedLevel (X.obj.p.degree i) ≤ r)
    (hy : ∀ j, t.signedLevel (Y.obj.p.degree j) ≤ s)
    (hs : r + s ≤ k) : LevelBound (X ⊗ Y) := by
  rintro ⟨i,j⟩
  change t.signedLevel (X.obj.p.degree i + Y.obj.p.degree j) ≤ _
  rw [map_add]
  exact (add_le_add (hx i) (hy j)).trans hs

/-- Products whose highest levels add without crossing the affine wall. -/
theorem tensor (a b : Weight t k) (hs : t.level a.val + t.level b.val ≤ k) :
    LevelBound (a.integrableModule ⊗ b.integrableModule) :=
  tensor_of_bounds a.integrable_level b.integrable_level (by exact_mod_cast hs)

end DynkinType.LevelBound
end CatLib.WZW
