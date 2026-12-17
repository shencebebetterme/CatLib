/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:02:25 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ExtendSimpleStep

/-! # Describing maps out of exact functors with projective simple values

Fix sections of `F(Pᵢ) → F(Sᵢ)` for the chosen simple projective covers.
A map out of `F(X)` is then equivalent to giving, for every `i`, a linear
family of maps out of `F(Sᵢ)` indexed by the morphisms `Pᵢ → X`.
The proof uses only one extra summand at each step of a composition series.
-/

@[expose] public section
namespace CatLib.SimpleProjectiveCovers
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*}
    [Category* C] [Abelian C] [Linear k C] [LocallyFinite k C]
    [Category* D] [Abelian D] [Linear k D] (P : SimpleProjectiveCovers C)
    (split : IsSplit k C) (F : C ⥤ D) [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (j : ∀ i : SimpleClass C, F.obj i.rep ⟶ F.obj (P.obj i))
    (hj : ∀ i, j i ≫ F.map (P.π i) = 𝟙 _)

include split hj in
/-- Descend a family of linear maps through the lifted simple generators. -/
theorem existsUnique_desc {X : C} {B : D}
    (b : ∀ i : SimpleClass C, (P.obj i ⟶ X) →ₗ[k] (F.obj i.rep ⟶ B)) :
    ∃! t : F.obj X ⟶ B, ∀ i (f : P.obj i ⟶ X), j i ≫ F.map f ≫ t = b i f := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  induction s with
  | zero z =>
    refine ⟨0, fun i f => ?_, fun t _ => (F.map_isZero z).eq_of_src _ _⟩
    rw [z.eq_zero_of_tgt f, map_zero, comp_zero, comp_zero]
  | snoc S ex simple _ ih =>
    let l := SimpleClass.of S.X₃
    let e : l.rep ≅ S.X₃ := SimpleClass.repOfIso S.X₃
    have := ex.epi_g
    obtain ⟨v, hv⟩ := Projective.factors (P.π l ≫ e.hom) S.g
    let q := j l ≫ F.map v
    have hq : q ≫ F.map S.g = F.map e.hom := by
      dsimp only [q]
      rw [Category.assoc, ← F.map_comp, hv, F.map_comp, ← Category.assoc,
        hj, Category.id_comp]
    let b' (i : SimpleClass C) := (b i).comp (Linear.rightComp k (P.obj i) S.f)
    obtain ⟨u, hu, unique⟩ := ih b'
    obtain ⟨t, ⟨ht, htq⟩, uniq⟩ := existsUnique_desc_of_section (ex.map_of_exact F)
      (F.mapIso e) q hq u (b l v)
    change F.map S.f ≫ t = u at ht
    change (j l ≫ F.map v) ≫ t = b l v at htq
    rw [Category.assoc] at htq
    refine ⟨t, ?_, ?_⟩
    · refine induction_on_cover_map k P split ex e v hv
        (fun i f => j i ≫ F.map f ≫ t = b i f) ?_ ?_
      · intro i f
        rw [F.map_comp, Category.assoc, ht]
        exact hu i f
      · intro f r hf
        rw [F.map_add, Functor.map_smul, Preadditive.add_comp, Linear.smul_comp,
          Preadditive.comp_add, Linear.comp_smul, hf, htq, map_add, map_smul]
    · intro t' h
      refine uniq t' ⟨unique _ ?_, ?_⟩
      · intro i f
        change j i ≫ F.map f ≫ F.map S.f ≫ t' = b i (f ≫ S.f)
        rw [← Category.assoc (F.map f), ← F.map_comp, h]
      · exact (Category.assoc _ _ _).trans (h l v)

end CatLib.SimpleProjectiveCovers
