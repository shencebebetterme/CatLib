/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:48:26 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Torsion
public import CatLib.CategoryTheory.Dagger.OrthogonalSplitting
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.TensorCategory.Unitary.Basic

/-! # Resolution of the identity by positive simple summands -/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]

@[simp] theorem dagger_zero (X Y : C) : dagger (0 : X ⟶ Y) = 0 := by
  simpa only [zero_smul, star_zero] using (dagger_smul (0 : ℂ) (0 : X ⟶ Y))

/-- Sums of positive squares are squares on the same object. -/
theorem add_square {X : C} (a b : X ⟶ X) :
    ∃ c : X ⟶ X, a ≫ dagger a + b ≫ dagger b = c ≫ dagger c := by
  let := endAlgebra X
  let := CStarAlgebra.spectralOrder (End X)
  let := CStarAlgebra.spectralOrderedRing (End X)
  obtain ⟨c,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (add_nonneg (star_mul_self_nonneg (End.of a)) (star_mul_self_nonneg (End.of b)))
  exact ⟨c.asHom, congrArg End.asHom h⟩

section
variable {D : Type*} [Category* D] [Abelian D] [Linear ℂ D] [LocallyFinite ℂ D] [CStarCategory D] {X : D}

private def fixedBy (p : X ⟶ X) : Submodule ℂ (X ⟶ X) where
  carrier := {a | a ≫ p = a}
  zero_mem' := zero_comp
  add_mem' {a b} ha hb := by
    change (a + b) ≫ p = _
    rw [Preadditive.add_comp, show a ≫ p = a from ha, show b ≫ p = b from hb]
  smul_mem' z a ha := by
    change (z • a) ≫ p = _
    rw [Linear.smul_comp, show a ≫ p = a from ha]

variable (ss : IsFiniteSemisimple X)
include ss

private theorem resolution (P : (X ⟶ X) → Prop) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b))
    (atom : ∀ (i : SimpleClass D) (f : X ⟶ i.rep), P (f ≫ dagger f))
    (p : X ⟶ X) (idem : p ≫ p = p) (sa : dagger p = p) : P p := by
  induction hn : Module.finrank ℂ (fixedBy p) using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases z : p = 0
    · exact z.symm ▸ zero
    obtain ⟨i,f,hf⟩ : ∃ (i : SimpleClass D) (f : i.rep ⟶ X), f ≫ p ≠ 0 := by
      by_contra! h
      exact z (Semisimple.map_ext_simple (𝟭 D) (f := p) (g := 0) ss fun i a => by simp [h])
    have := mono_of_nonzero_from_simple hf
    obtain ⟨u,hu⟩ := exists_isometric_mono (f ≫ p)
    let g := u.hom ≫ f ≫ p
    change g ≫ dagger g = 𝟙 _ at hu
    have gp : g ≫ p = g := by simp only [g, Category.assoc, idem]
    have pg : p ≫ dagger g = dagger g := by
      simpa only [DaggerCategory.dagger_comp, sa] using congrArg dagger gp
    let q := dagger g ≫ g
    have qp : q ≫ p = q := by unfold q; rw [Category.assoc, gp]
    have pq : p ≫ q = q := by unfold q; rw [← Category.assoc, pg]
    have qq : q ≫ q = q := by simp only [q, Category.assoc, reassoc_of% hu]
    have qn : q ≠ 0 := by
      intro hz
      have H : g = 0 := by
        simpa only [q, ← Category.assoc, hu, Category.id_comp, comp_zero] using g ≫= hz
      exact id_nonzero i.rep (hu.symm.trans (by rw [H,zero_comp]))
    have rp : (p - q) ≫ p = p - q := by rw [Preadditive.sub_comp, idem, qp]
    have lt : fixedBy (p - q) < fixedBy p := by
      constructor
      · intro a ha
        change a ≫ (p - q) = a at ha
        change a ≫ p = a
        exact (congrArg (fun b => b ≫ p) ha).symm.trans (by rw [Category.assoc,rp,ha])
      · intro h
        have e : q ≫ (p - q) = q := h (show q ∈ fixedBy p from qp)
        rw [Preadditive.comp_sub,qp,qq,sub_self] at e
        exact qn e.symm
    have rr : (p - q) ≫ (p - q) = p - q := by
      rw [Preadditive.comp_sub, rp, Preadditive.sub_comp, pq, qq, sub_self, sub_zero]
    have rs : dagger (p - q) = p - q := by
      have a := dagger_add (p - q) q
      rw [sub_add_cancel,sa,show dagger q = q by simp [q]] at a
      exact sub_eq_iff_eq_add.mpr a |>.symm
    have recP := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt lt) _ rr rs rfl
    have aq : P q := by simpa only [DaggerCategory.dagger_dagger] using atom i (dagger g)
    simpa only [sub_add_cancel] using add _ _ recP aq

/-- To prove an additive predicate on the identity, it suffices to check
squares of maps to the chosen simple representatives. -/
theorem simple_resolution (P : (X ⟶ X) → Prop) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b))
    (atom : ∀ (i : SimpleClass D) (f : X ⟶ i.rep), P (f ≫ dagger f)) : P (𝟙 X) :=
  resolution ss P zero add atom _ (Category.id_comp _) (DaggerCategory.dagger_id _)
end

end CatLib.CStarCategory
