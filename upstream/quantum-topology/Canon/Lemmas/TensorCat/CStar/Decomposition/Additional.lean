/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.CStar.Decomposition.
-/
module
public import Canon.Lemmas.TensorCat.AndersonMooreVafa.Additional
public import Canon.Lemmas.TensorCat.CStar.Decomposition
public import Canon.Lemmas.TensorCat.CStar.Inner.Additional
public import Canon.Lemmas.TensorCat.FusionSubcategory.Additional

@[expose] public section
/-! # C*-categories: isometric decompositions -/

universe v u

open CategoryTheory

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D]

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- The dagger of an isomorphism given by an equality of objects. -/
theorem DaggerCategory.dagger_eqToHom {X Y : D} (h : X = Y) :
    dagger (eqToHom h) = eqToHom h.symm := by
  subst h
  exact dagger_id X

namespace IsometricDecomposition

variable {Y : D} (d : IsometricDecomposition Y)

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- Morphisms out of `Y` are detected on the summands. -/
theorem hom_ext {Z : D} {x y : Y ⟶ Z} (h : ∀ a, d.v a ≫ x = d.v a ≫ y) : x = y := by
  rw [← Category.id_comp x, ← Category.id_comp y, ← d.sum_dagger_comp, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun a _ => by rw [Category.assoc, Category.assoc, h a]

omit [IsSemisimple D] [IsCStarCat D] in
/-- The summands of a class `i` are as many as the dimension of `Hom(i, Y)`. -/
theorem card_cls (i : SimpleClass D) :
    Nat.card {a : d.J // d.cls a = i} = Module.finrank ℂ (i.out ⟶ Y) := by
  classical
  -- the summands of class `i`, as morphisms out of the chosen object of `i`
  let w : {a : d.J // d.cls a = i} → (i.out ⟶ Y) := fun a =>
    eqToHom (congrArg SimpleClass.out a.2.symm) ≫ d.v a.1
  have horth : ∀ a b, w a ≫ dagger (w b) = if a = b then 𝟙 i.out else 0 := by
    intro a b
    show (eqToHom _ ≫ d.v a.1) ≫ dagger (eqToHom _ ≫ d.v b.1) = _
    rw [dagger_comp, dagger_eqToHom, Category.assoc]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, reassoc_of% (d.comp_dagger_self a.1), eqToHom_trans, eqToHom_refl]
    · rw [ite_eq_right hab, reassoc_of% (d.comp_dagger_of_ne a.1 b.1 fun h => hab (Subtype.ext h)),
        Limits.zero_comp, Limits.comp_zero]
  have hli : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have h1 := congrArg (fun f => f ≫ dagger (w b)) hc
    simp only [Preadditive.sum_comp, Linear.smul_comp, horth, Limits.zero_comp] at h1
    rw [Finset.sum_eq_single b (fun a _ hab => by rw [ite_eq_right hab, smul_zero])
      (fun h => absurd (Finset.mem_univ b) h), ite_eq_left rfl] at h1
    by_contra hcb
    exact id_nonzero i.out (by
      rw [← one_smul ℂ (𝟙 i.out), ← inv_mul_cancel₀ hcb, mul_smul, h1, smul_zero])
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    intro u _
    have hu : u = ∑ a, (u ≫ dagger (d.v a)) ≫ d.v a := by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum, d.sum_dagger_comp, Category.comp_id]
    rw [hu]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : d.cls a = i
    · obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ i.out inferInstance
        (u ≫ dagger (d.v a) ≫ eqToHom (congrArg SimpleClass.out ha))
      have h2 : (u ≫ dagger (d.v a)) ≫ d.v a = c • w ⟨a, ha⟩ :=
        calc (u ≫ dagger (d.v a)) ≫ d.v a
            = (u ≫ dagger (d.v a) ≫ eqToHom (congrArg SimpleClass.out ha)) ≫
                eqToHom (congrArg SimpleClass.out ha.symm) ≫ d.v a := by
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          _ = c • w ⟨a, ha⟩ := by
              rw [hc, Linear.smul_comp, Category.id_comp]
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [SimpleClass.hom_out_eq_zero_of_ne (Ne.symm ha) (u ≫ dagger (d.v a)), Limits.zero_comp]
      exact Submodule.zero_mem _
  exact (Module.finrank_eq_nat_card_basis (Module.Basis.mk hli hsp)).symm

omit [IsSemisimple D] [IsCStarCat D] in
/-- A diagonal matrix coefficient of an endomorphism is the multiple of the identity by
its `daggerInner`. -/
theorem comp_comp_dagger_self (x : End Y) (a : d.J) :
    d.v a ≫ x.asHom ≫ dagger (d.v a) = daggerInner (d.v a ≫ x.asHom) (d.v a) • 𝟙 (d.cls a).out := by
  rw [← Category.assoc]
  exact comp_dagger_eq_daggerInner_smul _ _

end IsometricDecomposition

end TensorCat
