/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:29:57 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Tensor
public import CatLib.Models.SlTwo.AdjointSix.Hexagon
public import CatLib.FusionCategory.FusionChannels.TensorRecognition
public import CatLib.TensorCategory.Ribbon.UniquePivot
public import CatLib.CategoryTheory.Monoidal.BraidingEquivalence
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.Modular.TwistTransport

/-! # Recognizing the two orientations by the twists of their labels

The generator has a summand in its own tensor square, so every pivot
ratio is trivial. The two pullbacks along label matchings are distinct
when the target twists separate the non-invertible objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = rule)
    (f : Label ≃ SimpleClass D) (g : categoryTable ℂ f = rule)

include h in
theorem pivot : Subsingleton (PivotalStructure C) := by
  apply subsingleton_pivotal_of_simple_scalars ℂ
  intro s i
  have edge (j k : Label) (p : allows 2 j k) :
      s.simpleScalar ℂ (e k) = s.simpleScalar ℂ (e 2) * s.simpleScalar ℂ (e j) := by
    have m : 0 < Module.finrank ℂ ((e k).rep ⟶ (e 2).rep ⊗ (e j).rep) := by
      change 0 < categoryTable ℂ e 2 j k
      rw [h]; exact Nat.zero_lt_one.trans_eq p.symm
    obtain ⟨_,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp m
    exact s.simpleScalar_tensor ℂ _ _ _ hf
  have u : s.simpleScalar ℂ (e 2) = 1 :=
    mul_left_cancel ((edge 2 2 (by decide)).symm.trans (mul_one _).symm)
  obtain ⟨k,rfl⟩ := e.surjective i
  obtain ⟨j,a,b⟩ := Frame.cubic_paths k
  rw [edge j k b,edge 2 j a,u,one_mul,one_mul]

/-- An equivalence matching every given label, before quotienting by
symmetries of the table. -/
def Matches [BraidedCategory C] [BraidedCategory D] : Prop :=
  ∃ E : LinearBraidedEquivalence ℂ C D,
    ∀ i, Nonempty (E.equiv.functor.obj (e i).rep ≅ (f i).rep)

theorem Matches.braided [BraidedCategory C] [BraidedCategory D] (w : Matches e f) :
    TensorCategory.IsBraidedEquivalent ℂ C D :=
  (TensorCategory.isBraidedEquivalent_iff_nonempty ℂ C D).mpr ⟨w.choose⟩

theorem Matches.ribbon [BraidedCategory C] [BraidedCategory D] (w : Matches e f)
    (r : RibbonStructure D) : Nonempty (RibbonStructure C) :=
  ⟨r.pullback w.choose.equiv.functor⟩

include h in
theorem Matches.twist [BraidedCategory C] [BraidedCategory D] (w : Matches e f)
    (r : RibbonStructure C) (s : RibbonStructure D) (i : Label) :
    twistScalar ℂ r (e i) = twistScalar ℂ s (f i) := by
  obtain ⟨E,m⟩ := w
  have := pivot e h
  have a := r.map_of_unique_pivot s E.equiv.functor
  rw [← twistScalar_map_equivalence r s E.equiv a]
  exact congrArg _ (SimpleClass.eq_of_iso
    (SimpleClass.mapRepIso E.equiv.functor (e i) ≪≫ (m i).some))

include h g in
theorem pull [d : BraidedCategory D] (a : parameter e h = parameter f g) :
    ∃ b : BraidedCategory C, letI := b; Matches e f := by
  obtain ⟨F,m,x,l,z,w⟩ := tensor_labels e h f g a
  let b := pullBraiding F d
  let := b
  let p : F.Braided := TensorGenerators.pullBraided F
  let E : LinearBraidedEquivalence ℂ C D :=
    { equiv := F.asEquivalence, braided := p, additive := x, linear := l }
  exact ⟨b,E,w⟩

include h g in
/-- Given a ribbon target whose twists separate the non-invertibles,
one of the two matchings lifts for each specified source braiding. -/
theorem alternatives [b : BraidedCategory C] [BraidedCategory D]
    (s : RibbonStructure D) (sep : twistScalar ℂ s (f 2) ≠ twistScalar ℂ s (f 3))
    (a : parameter e h = parameter f g) :
    Matches e f ∨ Matches e (swap.trans f) := by
  obtain ⟨b₀,p⟩ := pull e h f g a
  obtain ⟨b₁,q⟩ := pull e h (swap.trans f) (swapped f g)
    (a.trans (parameter_independent f g _ (swapped f g)))
  have ne : b₀ ≠ b₁ := by
    rintro rfl
    let := b₀
    change Matches e f at p
    change Matches e (swap.trans f) at q
    obtain ⟨r⟩ := Matches.ribbon e f p s
    exact sep ((Matches.twist e h f p r s 2).symm.trans
      (Matches.twist e h (swap.trans f) q r s 2))
  obtain ⟨P⟩ := frame e h
  have rev := (P.dichotomy h b₀ b₁).resolve_left (Ne.symm ne)
  rcases P.dichotomy h b₀ b with t|t
  · subst b; exact .inl p
  · have u := t.trans rev.symm
    clear t; subst b; exact .inr q

include h g in
/-- For a prescribed matching the parameter and one twist scalar suffice. -/
theorem matches_iff [BraidedCategory C] [BraidedCategory D]
    (r : RibbonStructure C) (s : RibbonStructure D)
    (sep : twistScalar ℂ s (f 2) ≠ twistScalar ℂ s (f 3)) :
    Matches e f ↔ parameter e h = parameter f g ∧
      twistScalar ℂ r (e 2) = twistScalar ℂ s (f 2) := by
  constructor
  · intro p
    exact ⟨(tensor_iff e h f g).mp (Matches.braided e f p).isTensorEquivalent,
      Matches.twist e h f p r s 2⟩
  · rintro ⟨a,t⟩
    refine (alternatives e h f g s sep a).resolve_right (fun q => ?_)
    exact sep (t.symm.trans (Matches.twist e h (swap.trans f) q r s 2))

end CatLib.RankFour.AdjointSix
