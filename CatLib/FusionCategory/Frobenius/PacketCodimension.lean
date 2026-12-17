/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:55:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimitiveSupport

/-! # Codimension bounds from local primitives

The primitives omitting a mark outside a nonempty set T are affinely
independent. All solve the equations on T, hence their differences
belong to the common fixed space on T.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (irr : B.ρ.IsIrreducible) (b : cocycles₁ B)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)
    (bad : H1π B b ≠ 0)

include hr ok size irr hb bad

theorem independent_omissions (x : S → B)
    (hx : ∀ k i j : S, i ≠ k → j ≠ k → bothEnds n r i j ∈ fixesNegative b (x k))
    {ι : Type} [Fintype ι] (t : ι → S) (inj : Function.Injective t)
    {p : S} (miss : p ∉ Set.range t) : LinearIndependent ℂ (fun i => (x (t i),(1 : ℂ))) := by
  rw [Fintype.linearIndependent_iff]
  intro c rel i
  by_contra hi
  let d := Function.extend t c (fun _ => 0)
  have at_t (j) : d (t j) = c j := inj.extend_apply _ _ _
  have off (j) (h : j ∉ Set.range t) : d j = 0 := Function.extend_apply' c (fun _ => 0) j h
  have eq : ∑ j, d j • (x j,(1 : ℂ)) = 0 := by
    rw [← rel]
    symm
    refine Fintype.sum_of_injective t inj _ _ ?_ ?_
    · intro j hj
      rw [off j hj,zero_smul]
    intro j
    rw [at_t]
  exact relation_support B hr ok size irr b hb bad x hx d eq (i := t i)
    (by rwa [at_t]) p (off _ miss)

theorem fixed_bound (T : Finset ℕ) (sub : T ⊆ S) :
    S.card ≤ T.card + finrank ℂ (fixedOnMarks B T) + 1 := by
  by_cases empty : T = ∅
  · subst T
    have top : fixedOnMarks B ∅ = ⊤ := top_unique fun v _ a h => (Finset.notMem_empty _ h).elim
    rw [top,finrank_top]
    by_contra! small
    exact bad (packet_chain B hr ok size (by omega) irr b hb)
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  by_cases all : T = S
  · subst T; omega
  have lt := Finset.card_lt_card (show T ⊂ S from ⟨sub,fun h => all (Finset.Subset.antisymm sub h)⟩)
  obtain ⟨f,hf⟩ := exists_face (r := r) ok (by omega) T lt
  obtain ⟨v,hv⟩ := hb f
  choose x hx using omitted B b ok (by omega) hb
  let I := ↥(S \ T)
  let t (i : I) : S := ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩
  have inj : Function.Injective t := fun _ _ e => Subtype.ext (congrArg (Subtype.val : S → ℕ) e)
  have miss : (⟨p,sub hp⟩ : S) ∉ Set.range t := by
    rintro ⟨i,eq⟩
    exact (Finset.mem_sdiff.mp i.property).2 ((show i.val = p from congrArg Subtype.val eq).symm ▸ hp)
  have li := independent_omissions B hr ok size irr b hb bad x hx t inj miss
  let K := fixedOnMarks B T
  have diff (i : I) : x (t i) - v ∈ K := by
    intro a h₁ h₂
    let l : S := ⟨a.val.1,a.property.1⟩
    let u : S := ⟨a.val.2,a.property.2.1⟩
    have le : l < u := a.property.2.2
    have ne (j : S) (h : j.val ∈ T) : j ≠ t i := by
      rintro rfl
      exact (Finset.mem_sdiff.mp i.property).2 h
    have e := hx (t i) l u (ne l h₁) (ne u h₂)
    rw [both_lt le,edge,dite_eq_left le] at e
    have eq : B.ρ (cutInterval n r S a) (x (t i)) - x (t i) = b (cutInterval n r S a) := e
    have ev : B.ρ (cutInterval n r S a) v - v = b (cutInterval n r S a) := hv ⟨_,hf a h₁ h₂⟩
    rw [map_sub,eq_add_of_sub_eq eq,eq_add_of_sub_eq ev,add_sub_add_left_eq_sub]
  let y (i : I) : K × ℂ := (⟨_,diff i⟩,1)
  let L : K × ℂ →ₗ[ℂ] B × ℂ :=
    { toFun := fun z => (z.1.val + z.2 • v,z.2)
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [mul_smul,smul_add] }
  have eq : L ∘ y = fun i => (x (t i),(1 : ℂ)) := by ext <;> simp [L,y]
  have a := (LinearIndependent.of_comp L (v := y) (eq.symm ▸ li)).fintype_card_le_finrank
  unfold I K at a
  rw [Fintype.card_coe,Finset.card_sdiff_of_subset sub,finrank_prod,finrank_self] at a
  omega

end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Module Disk.Cuts Boundary

/-- Joint detection for semisimple coefficients whenever the common
fixed space on T has dimension less than the number of omitted marks
minus one. -/
theorem boundary_packet_fixed_space {n r : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (ss : B.ρ.IsSemisimpleRepresentation)
    (T : Finset ℕ) (sub : T ⊆ S) (lt : T.card + finrank ℂ (fixedOnMarks B T) + 1 < S.card) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  apply joint_of_simple_subrepresentations _ B ss
  intro C _ irr i inj eq b hb
  by_contra bad
  have le := Chord.fixed_bound C hr ok size irr b hb bad T sub
  let f : fixedOnMarks C T →ₗ[ℂ] fixedOnMarks B T :=
    (i.comp (fixedOnMarks C T).subtype).codRestrict _ (by
      intro x a h k
      change B.ρ _ (i x.val) = i x.val
      rw [← eq,x.property a h k])
  have fi : Function.Injective f := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  have h := LinearMap.finrank_le_finrank_of_injective fi
  omega

end CatLib.Frobenius.External
