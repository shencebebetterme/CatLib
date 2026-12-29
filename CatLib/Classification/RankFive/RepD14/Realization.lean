/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:29:50 +08:00
-/
module

public import CatLib.Classification.RankFive.RepD14.TensorClasses

/-! # Realizing the seven marked twists of dihedral type

Inducing a line in a free inversion orbit produces a simple doublet.
A cyclic relabelling makes it the first doublet, giving a realization
for every value of the twist on that label.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepD14
open CategoryTheory FusionCenter FusionTable LowRankPointed
open GeneralizedDihedral PointedBraiding
open CatLib.RepD14 (Root rotation)
attribute [local instance] Abelian.hasFiniteBiproducts BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

private theorem rotate_to : ∀ i : Fin 5, IntegralRule.repD14.degrees i = 2 →
    ∃ p : Equiv.Perm (Fin 5), p 2 = i ∧
      ∀ a b c, RankFive.table .repD14 (p a) (p b) (p c) = RankFive.table .repD14 a b c := by
  have h : ∀ i : Fin 5, IntegralRule.repD14.degrees i = 2 →
      i = 2 ∨ i = rotation 2 ∨ i = rotation.symm 2 := by decide +kernel
  intro i hi
  rcases h i hi with rfl|rfl|rfl
  · exact ⟨Equiv.refl _,rfl,by intros; rfl⟩
  · exact ⟨rotation,rfl,by decide +kernel⟩
  · exact ⟨rotation.symm,rfl,by decide +kernel⟩

theorem realized_in_model (t : Fin 3) (a : Seven) (ne : a ≠ 1) :
    ∃ e : Fin 5 ≃ SimpleClass (action t).Model, categoryTable ℂ e = RankFive.table .repD14 ∧
      twistScalar ℂ (action t).ribbon (e 2) = (root ((form t).q a) : ℂ) := by
  let K := action t
  have free : ∀ g, K.onDegrees g a = a → g = 1 :=
    (by decide +kernel : ∀ x : Seven, x ≠ 1 → ∀ g, inversion Seven g x = x → g = 1) a ne
  let := K.simple_induced a free
  let j := SimpleClass.of (K.induced a)
  have spin : twistScalar ℂ K.ribbon j = (root ((form t).q a) : ℂ) := by
    rw [← diagonal]
    exact twistScalar_of_iso K.ribbon j (SimpleClass.repOfIso _) (K.induced_twist a)
  obtain ⟨e,he⟩ := model_table t
  obtain ⟨i,hi⟩ := e.surjective j
  have d : (IntegralRule.repD14.degrees i : ℝ) = 2 := by
    rw [← IntegralRule.repD14.dimension he,hi,fusionFPDim_iso ℂ (SimpleClass.repOfIso _),
      K.induced_dimension,show Fintype.card Two = 2 by decide]
    norm_num
  obtain ⟨p,hp,h⟩ := rotate_to i (by exact_mod_cast d)
  refine ⟨p.trans e,?_,?_⟩
  · funext x y z
    change categoryTable ℂ e (p x) (p y) (p z) = _
    rw [he,h]
  · rw [Equiv.trans_apply,hp,hi]
    exact spin

theorem realized_at_index (z : Root) :
    let K := action (tensorIndex z)
    ∃ e : Fin 5 ≃ SimpleClass K.Model, categoryTable ℂ e = RankFive.table .repD14 ∧
      twistScalar ℂ K.ribbon (e 2) = z := by
  obtain ⟨i,rfl⟩ := roots.surjective z
  have enum : ∀ j : Exponent, ∃ a : Seven, a ≠ 1 ∧ (form (orbit j)).q a = j.val := by
    decide +kernel
  obtain ⟨a,ne,ea⟩ := enum i
  obtain ⟨e,h,q⟩ := realized_in_model (orbit i) a ne
  rw [ea] at q
  rw [tensorIndex,Equiv.symm_apply_apply]
  exact ⟨e,h,q⟩

theorem realizable (z : Root) :
    ∃ P : RibbonRealization.{1,0} ℂ laws, twistScalar ℂ P.ribbon (P.labels 2) = z := by
  obtain ⟨e,h,q⟩ := realized_at_index z
  exact ⟨.ofTable ℂ laws _ e h (action (tensorIndex z)).ribbon,q⟩

end CatLib.RankFive.RepD14
