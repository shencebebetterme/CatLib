/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:12:29 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MixedPointedFibers
public import CatLib.CategoryTheory.Abelian.Finite

/-! # Independence of coefficients from distinct simples

Forgetting from G to k-vector spaces preserves simple quotients as
surjections. To separate their pullbacks, remove one quotient at a time
by restricting to its kernel. A filtered refinement of pointed fibers
reduces any relation between mixed coefficients to such a relation.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits Module
open scoped Classical ZeroObject
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C]
    (F G : C ⥤ ModuleCat.{u} k)

private lemma restrict_ne_zero {Z : C} {i j : SimpleClass C} (hij : i ≠ j)
    {p : Z ⟶ i.rep} {q : Z ⟶ j.rep} (hp : p ≠ 0) (hq : q ≠ 0) :
    kernel.ι p ≫ q ≠ 0 := by
  intro hz
  have := epi_of_nonzero_to_simple hp
  let g := Abelian.epiDesc p q hz
  have e : p ≫ g = q := Abelian.comp_epiDesc _ _ _
  have hg : g ≠ 0 := fun h => hq (by rw [← e, h, comp_zero])
  have := isIso_of_hom_simple hg
  exact hij (by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso g⟩)

omit [Abelian C] in
private lemma pullback_comp {W Z X : C} (r : W ⟶ Z) (f : Z ⟶ X) (φ : Dual k (G.obj X)) :
    (G.map r).hom.dualMap ((G.map f).hom.dualMap φ) =
      (G.map (r ≫ f)).hom.dualMap φ := by
  rw [G.map_comp]
  rfl

variable [G.Additive] [PreservesFiniteColimits G]

omit [G.Additive] in
private lemma simple_pullback_ne_zero {Z X : C} [Simple X] {p : Z ⟶ X}
    (hp : p ≠ 0) {φ : Dual k (G.obj X)} (hφ : φ ≠ 0) :
    (G.map p).hom.dualMap φ ≠ 0 := by
  intro h
  have := epi_of_nonzero_to_simple hp
  have hs := (ModuleCat.epi_iff_surjective (G.map p)).mp inferInstance
  apply hφ
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact DFunLike.congr_fun h x

private lemma pullbacks_independent (φ : ∀ i : SimpleClass C, Dual k (G.obj i.rep))
    (hφ : ∀ i, φ i ≠ 0) (c : SimpleClass C → k) (s : Finset (SimpleClass C))
    {Z : C} (f : ∀ i : SimpleClass C, Z ⟶ i.rep) (hf : ∀ i ∈ s, f i ≠ 0)
    (hz : ∑ i ∈ s, c i • (G.map (f i)).hom.dualMap (φ i) = 0) :
    ∀ i ∈ s, c i = 0 := by
  induction s using Finset.induction_on generalizing Z with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self _ _)
    let r := kernel.ι (f a)
    have hn (i) (hi : i ∈ s) : r ≫ f i ≠ 0 :=
      restrict_ne_zero (i := a) (j := i) (fun e => ha (e.symm ▸ hi)) hfa
        (hf i (Finset.mem_insert_of_mem hi))
    have hr : (G.map (r ≫ f a)).hom.dualMap (φ a) = 0 := by
      rw [show r ≫ f a = 0 from kernel.condition _, G.map_zero]
      ext
      simp
    have hz' := congrArg ((G.map r).hom.dualMap) hz
    rw [Finset.sum_insert ha, map_add, map_sum, map_zero] at hz'
    simp only [map_smul, pullback_comp, hr, smul_zero, zero_add] at hz'
    have hs := ih (fun i => r ≫ f i) hn hz'
    have hsum : ∑ i ∈ s, c i • (G.map (f i)).hom.dualMap (φ i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hs i hi, zero_smul]
    rw [Finset.sum_insert ha, hsum, add_zero] at hz
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact (smul_eq_zero.mp hz).resolve_right (simple_pullback_ne_zero G hfa (hφ _))
    · exact hs i h

variable [PreservesFiniteLimits F]

private lemma common_simple_point (x : ∀ i : SimpleClass C, F.obj i.rep)
    (s : Finset (SimpleClass C)) :
    ∃ (Z : C) (z : F.obj Z) (f : ∀ i : SimpleClass C, Z ⟶ i.rep),
      ∀ i ∈ s, (F.map (f i)).hom z = x i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨Z,z,f,hf⟩ := ih
    obtain ⟨W,w,p,q,hp,hq⟩ := common_point F (x a) z
    refine ⟨W, w, Function.update (fun i => q ≫ f i) a p, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · simpa using hp
    · have hia : i ≠ a := fun e => ha (e ▸ h)
      rw [Function.update_of_ne hia, F.map_comp]
      change (F.map (f i)).hom ((F.map q).hom w) = x i
      rw [hq, hf i h]

/-- Choosing a nonzero vector and covector for each simple class gives a
linearly independent family in the mixed colimit. The family may be infinite. -/
theorem simpleCoefficients_independent [F.Additive] [EssentiallySmall.{u} C]
    [HasColimit (mixedDual F G)] (x : ∀ i : SimpleClass C, F.obj i.rep)
    (φ : ∀ i : SimpleClass C, Dual k (G.obj i.rep)) (hx : ∀ i, x i ≠ 0) (hφ : ∀ i, φ i ≠ 0) :
    LinearIndependent k (fun i => mixedCoeff F G i.rep (x i) (φ i)) := by
  apply linearIndependent_iff'.mpr
  intro s c hz
  obtain ⟨Z,z,f,hf⟩ := common_simple_point F x s
  have hz' : mixedCoeff F G Z z (∑ i ∈ s, c i • (G.map (f i)).hom.dualMap (φ i)) = 0 := by
    rw [map_sum, ← hz]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, ← mixedCoeff_map, hf i hi]
  obtain ⟨W,w,p,hw,hzero⟩ := mixedCoeff_vanish F G Z z _ hz'
  simp only [map_sum, map_smul, pullback_comp] at hzero
  refine pullbacks_independent G φ hφ c s (fun i => p ≫ f i) ?_ hzero
  intro i hi h
  apply hx i
  rw [← hf i hi, ← hw]
  change (F.map p ≫ F.map (f i)).hom w = 0
  rw [← F.map_comp, h, F.map_zero]
  rfl

end CatLib.MatrixCoefficient
