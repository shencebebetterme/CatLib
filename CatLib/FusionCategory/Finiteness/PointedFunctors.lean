/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:45:54 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.Functors
public import CatLib.CategoryTheory.Linear.ScaleIso
public import CatLib.CategoryTheory.Linear.SchurIso
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.CategoryTheory.Monoidal.TensorDefect
public import CatLib.FusionCategory.Pointed.Basic
public import CatLib.GroupTheory.RootableUnits
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Finiteness of tensor functors out of pointed fusion categories

The tensor square of a natural isomorphism on two invertible simples
has a scalar defect `j(a,b)`. Multiplying its cocycle identity over
the last variable makes `j^|G|` a coboundary. Rescaling the isomorphism
therefore reduces the possible defects to functions `G² → μ_|G|(k)`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- For a two-cocycle with divisible coefficients, choose a one-cochain `u`
so that `j(a,b) u(ab) / (u(a) u(b))` has order dividing `|G|`. -/
theorem exists_torsion_multiplier {G A : Type*} [Group G] [Fintype G] [CommGroup A]
    [RootableBy A ℕ] (j : G → G → A)
    (c : ∀ a b t, j a b * j (a*b) t = j b t * j a (b*t)) :
    ∃ u : G → A, ∀ a b, (j a b * u (a*b) / (u a * u b)) ^ Fintype.card G = 1 := by
  choose u hu using fun a => RootableBy.surjective_pow A ℕ
    (Fintype.card_pos (α := G)).ne' (∏ t, j a t)
  refine ⟨u, fun a b => ?_⟩
  have e := Finset.prod_congr (s₁ := Finset.univ) rfl (fun t _ => c a b t)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib,
    show ∏ t, j a (b*t) = ∏ t, j a t from Equiv.prod_comp (Equiv.mulLeft b) (j a), mul_comm (∏ t, j b t)] at e
  simp only [div_pow, mul_pow, hu, e, div_self']

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [PointedFusionCategory k C] [FusionCategory k D]
  {F H : C ⥤ D} [F.Monoidal] [H.Monoidal] [F.Additive] [H.Additive] [F.Linear k] [H.Linear k]

omit [F.Additive] [H.Additive] [F.Linear k] [H.Linear k] in
/-- On a pair of invertible objects the tensor defect is a unit scalar. -/
theorem exists_tensorDefect (e : F ≅ H) {X Y : C} (x : IsTensorInvertible X)
    (y : IsTensorInvertible Y) : ∃ a : kˣ, TensorDefect e X Y a := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let : Simple (F.obj X ⊗ F.obj Y) := ((x.map F).tensor (y.map F)).simple
  exact exists_unit_smul_iso (split_of_isAlgClosed D k (F.obj X ⊗ F.obj Y))
    (Functor.Monoidal.μIso F X Y ≪≫ e.app (X ⊗ Y))
    ((e.app X ⊗ᵢ e.app Y) ≪≫ Functor.Monoidal.μIso H X Y)

section
variable {G : Type*} [Group G] [Fintype G] (l : G ≃ SimpleClass C)
  (prod : ∀ a b, (l a).rep ⊗ (l b).rep ≅ (l (a*b)).rep)
local notation "X" => fun a => SimpleClass.rep (l a)

include prod in
/-- Any natural isomorphism of tensor functors on a pointed source can
be replaced by one whose tensor defects are `|G|`-th roots of unity. -/
theorem exists_torsion_tensorDefect (e : F ≅ H) :
    ∃ (f : F ≅ H) (j : G → G → rootsOfUnity (Fintype.card G) k),
      ∀ a b, TensorDefect f ((X) a) ((X) b) (j a b).val := by
  let pt := (inferInstance : PointedTensorCategory k C).pointed
  have inv (a : G) := pt ((X) a) inferInstance
  choose j hj using fun a b => exists_tensorDefect k e (inv a) (inv b)
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  have c (a b t) : j a b * j (a*b) t = j b t * j a (b*t) := by
    let : Simple (H.obj ((X) a ⊗ (X) b ⊗ (X) t)) :=
      (((inv a).tensor ((inv b).tensor (inv t))).map H).simple
    exact (hj a b).cocycle ((hj (a*b) t).of_iso (prod a b) (Iso.refl _))
      (hj b t) ((hj a (b*t)).of_iso (Iso.refl _) (prod b t)) (id_nonzero _)
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨u,hu⟩ := exists_torsion_multiplier j c
  let f := Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) F H
    (fun i => scaleIsoByUnit (u (l.symm i)) (e.app i.rep))
  have app (a) : f.hom.app ((X) a) = (u a : k) • e.hom.app ((X) a) := by
    simp [f, scaleIsoByUnit]
  refine ⟨f, fun a b => ⟨_, hu a b⟩, fun a b => ?_⟩
  apply (hj a b).rescale (app a) (app b)
  apply (cancel_mono (H.map (prod a b).hom)).mp
  rw [← f.hom.naturality, app, Linear.comp_smul, Linear.smul_comp, e.hom.naturality]

end
/-- For a pointed fusion source and arbitrary fusion target, every family
of linear tensor functors admits a finite list of representatives up to
**monoidal** natural isomorphism. No characteristic-zero assumption is needed. -/
theorem finite_tensorFunctors_of_pointed {A : Type*} (T : A → C ⥤ D)
    [∀ a, (T a).Additive] [∀ a, (T a).Monoidal] [∀ a, (T a).Linear k] :
    ∃ s : Finset A, ∀ a, ∃ b ∈ s, ∃ e : T a ≅ T b, e.hom.IsMonoidal := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let G := (Skeleton C)ˣ
  let l : G ≃ SimpleClass C :=
    (simpleClassEquivTensorUnits (inferInstance : PointedTensorCategory k C).pointed).symm
  let : Finite G := Finite.of_equiv _ l.symm
  let := Fintype.ofFinite G
  have degree (a : G) : toSkeleton (l a).rep = (a : Skeleton C) := by
    exact (simpleClassEquivTensorUnits_val (inferInstance : PointedTensorCategory k C).pointed (l a)).symm.trans (congrArg Units.val (l.symm_apply_apply a))
  let prod (a b : G) : (l a).rep ⊗ (l b).rep ≅ (l (a*b)).rep :=
    (toSkeleton_eq_toSkeleton_iff.mp (by rw [Skeleton.toSkeleton_tensorObj, degree, degree, degree]; rfl)).some
  obtain ⟨s,hs⟩ := finite_underlying_tensorFunctors k T
  let U := rootsOfUnity (Fintype.card G) k
  let B := ↥s × (G → G → U)
  have code (a : A) : ∃ t : B, ∃ f : T t.1.val ≅ T a,
      ∀ x y, TensorDefect f (l x).rep (l y).rep (t.2 x y).val := by
    obtain ⟨b,hb,⟨e⟩⟩ := hs a
    obtain ⟨f,j,h⟩ := exists_torsion_tensorDefect k l prod e.symm
    exact ⟨(⟨b,hb⟩,j),f,h⟩
  choose t ht using code
  let R := Set.range t
  let := Fintype.ofFinite R
  choose r hr using fun x : R => x.property
  refine ⟨Finset.univ.image r, fun a => ?_⟩
  let x : R := ⟨t a,a,rfl⟩
  refine ⟨r x, Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
  obtain ⟨f,hf⟩ := ht a
  have hr' := ht (r x)
  rw [show t (r x) = t a from hr x] at hr'
  obtain ⟨g,hg⟩ := hr'
  refine ⟨f.symm ≪≫ g, isMonoidal_of_simple_pairs (IsMultifusionCategory.semisimple (k := k)) _ ?_⟩
  intro i j
  obtain ⟨b,rfl⟩ := l.surjective i
  obtain ⟨c,rfl⟩ := l.surjective j
  exact (hf b c).cancel (hg b c)

/-- Pairwise monoidally nonisomorphic tensor functors out of a pointed
fusion category form a finite family. -/
theorem finite_of_pairwise_tensorFunctors_of_pointed {A : Type*} (T : A → C ⥤ D)
    [∀ a, (T a).Additive] [∀ a, (T a).Monoidal] [∀ a, (T a).Linear k]
    (sep : ∀ a b, ∀ e : T a ≅ T b, e.hom.IsMonoidal → a = b) : Finite A := by
  obtain ⟨s,hs⟩ := finite_tensorFunctors_of_pointed k T
  apply Set.finite_univ_iff.mp
  refine s.finite_toSet.subset fun a _ => ?_
  obtain ⟨b,hb,e,h⟩ := hs a
  exact (sep a b e h).symm ▸ hb

end CatLib
