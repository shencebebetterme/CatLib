/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:53:36 +08:00
-/
module

public import CatLib.TensorCategory.DominantEquivalence
public import CatLib.TensorCategory.InjectiveSimples

/-! # Dimension comparison for full tensor embeddings (EGNO 6.3.3)

A lift from the target cover to the image of the source cover is epic.
The dimension comparison is strict if a simple is missing, or if the
kernel of even one such lift is nonzero.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiTensorStructure
open CategoryTheory Limits MonoidalCategory GrothendieckRing
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D} [F.Additive]
    (q : QuasiTensorStructure k F)
    (simple : ∀ X : C, Simple X → Simple (F.obj X))

include q simple in
/-- A simple quotient of an image is the image of a simple constituent. -/
theorem simple_quotient_image {X : C} {Y : D} [Simple Y] (f : F.obj X ⟶ Y) (nz : f ≠ 0) :
    ∃ S : C, Simple S ∧ Nonempty (F.obj S ≅ Y) := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  induction s with
  | zero h => exact (nz ((F.map_isZero h).eq_zero_of_src f)).elim
  | snoc T ht hs _ ih =>
    by_cases h : F.map T.f ≫ f = 0
    · have := (q.exactSeq T ht).epi_g
      obtain ⟨g, hg⟩ := (q.exactSeq T ht).exact.desc' f h
      have ng : g ≠ 0 := by
        intro z
        apply nz
        rw [← hg, z, comp_zero]
      have : Simple (T.map F).X₃ := simple T.X₃ hs
      have := isIso_of_hom_simple ng
      exact ⟨_, hs, ⟨asIso g⟩⟩
    · exact ih _ h

end

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] {F : C ⥤ D} [F.Additive]
    (q : QuasiTensorStructure k F)
    (simple : ∀ X : C, Simple X → Simple (F.obj X))

local notation "I" => SimpleClass C
local notation "J" => SimpleClass D
local notation "dC" => dimensionCharacter (C := C) k
local notation "dD" => dimensionCharacter (C := D) k

variable [F.Full]

omit [IsAlgClosed k] in
include q simple in
/-- The image of a projective cover still has essential projection to its top.
This statement does not require its image to be projective. -/
theorem image_cover_epi (P : SimpleProjectiveCovers C) (i : I) {T : D}
    (b : T ⟶ F.obj (P.obj i)) [Epi (b ≫ F.map (P.π i))] : Epi b := by
  apply epi_of_injective_precomp_simple b (LocallyFinite.finite_length (k := k) _)
  intro j g g' he
  by_contra ne
  let u := g - g'
  have nz : u ≠ 0 := sub_ne_zero.mpr ne
  have zero : b ≫ u = 0 := by simp only [u, Preadditive.comp_sub, he, sub_self]
  obtain ⟨S, s, ⟨e⟩⟩ := q.simple_quotient_image k simple u nz
  obtain ⟨v, hv⟩ := ((P.isCover i).homToSimpleEquiv k S).surjective
    (F.preimage (u ≫ e.inv))
  change P.π i ≫ v = _ at hv
  have eq : F.map (P.π i) ≫ F.map v = u ≫ e.inv := by
    rw [← F.map_comp, hv, F.map_preimage]
  have van : F.map v = 0 := by
    apply (cancel_epi (b ≫ F.map (P.π i))).mp
    rw [Category.assoc, eq, ← Category.assoc, zero, zero_comp, comp_zero]
  apply nz
  apply (cancel_mono e.inv).mp
  rw [← eq, van, comp_zero, zero_comp]

omit [F.Full] [F.Additive] in
/-- If every projective cover is in the essential image, every object is a
quotient of an image. -/
theorem dominant_of_covers (F : C ⥤ D) [F.Additive] (Q : SimpleProjectiveCovers D)
    (surj : ∀ j : J, F.essImage (Q.obj j)) : IsDominant F := by
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := Fintype.ofFinite J
  choose X h using surj
  intro Y
  let T := Projective.over Y
  let V := fun a : (j : J) × Fin (Module.finrank k (T ⟶ j.rep)) => X a.1
  let := preserves_family k F V
  let e : F.obj (⨁ V) ≅ T := F.mapBiproduct V ≪≫
    biproduct.mapIso (fun a => (h a.1).some) ≪≫
      (Q.decomposition k (split_of_isAlgClosed D k) T).symm
  exact ⟨⨁ V, _, 𝟙 _, e.hom ≫ Projective.π Y, inferInstance, inferInstance⟩

omit [F.Full] [F.Additive] in
private theorem sum_comparison {A B : Type*} [Fintype A] [Fintype B]
    (a : A ↪ B) (f : A → ℝ) (g : B → ℝ) (pos : ∀ j, 0 < g j)
    (le : ∀ i, f i ≤ g (a i)) :
    (∑ i, f i) ≤ ∑ j, g j ∧
    ((∑ i, f i) = ∑ j, g j → Function.Surjective a ∧ ∀ i, f i = g (a i)) := by
  have first := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
  have bound (s : Finset B) (h : ∀ i, a i ∈ s) : (∑ i, g (a i)) ≤ ∑ j ∈ s, g j := by
    rw [← Finset.sum_map _ a g]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => (pos j).le)
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact h i
  have second := bound Finset.univ fun _ => Finset.mem_univ _
  refine ⟨first.trans second, fun eq => ⟨fun j => ?_, fun i =>
    (Finset.sum_eq_sum_iff_of_le (fun l _ => le l)).mp
      (le_antisymm first (second.trans_eq eq.symm)) i (Finset.mem_univ _)⟩⟩
  by_contra miss
  have lower := first.trans (bound (Finset.univ.erase j) fun i =>
    Finset.mem_erase.mpr ⟨fun e => miss ⟨i, e⟩, Finset.mem_univ _⟩)
  have upper := Finset.sum_erase_add Finset.univ g (Finset.mem_univ j)
  linarith [pos j]

include q simple in
/-- Comparing covers proves the dimension bound, and equality makes the
embedding dominant. Only exactness, the quasi-tensor comparisons, fullness,
and preservation of simples enter this argument. -/
theorem dimension_bound_of_simple :
    FiniteTensorCategory.globalFPDim k C ≤ FiniteTensorCategory.globalFPDim k D ∧
    (FiniteTensorCategory.globalFPDim k C = FiniteTensorCategory.globalFPDim k D → IsDominant F) := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := q.faithful
  let P := SimpleProjectiveCovers.choose k C
  let Q := SimpleProjectiveCovers.choose k D
  let (i : I) : Simple (F.obj i.rep) := simple _ inferInstance
  let a : I ↪ J := {
    toFun i := SimpleClass.of (F.obj i.rep)
    inj' := by
      intro i l h
      obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp h
      simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨F.preimageIso e⟩ }
  let e (i : I) : (a i).rep ≅ F.obj i.rep := SimpleClass.repOfIso _
  have ep (i : I) : Epi (F.map (P.π i)) := by
    exact (q.exactSeq _ (ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact (P.π i))
      (inferInstanceAs (Mono (kernel.ι (P.π i)))) (P.isCover i).epi)).epi_g
  let b (i : I) := Projective.factorThru (Q.π (a i) ≫ (e i).hom) (F.map (P.π i))
  have epi (i : I) : Epi (b i) := by
    have := (Q.isCover (a i)).epi
    have : Epi (b i ≫ F.map (P.π i)) := by
      rw [show b i ≫ _ = _ from Projective.factorThru_comp ..]
      infer_instance
    exact q.image_cover_epi k simple P i (b i)
  have split (i : I) : dD (of (Q.obj (a i))) =
      dD (of (kernel (b i))) + dC (of (P.obj i)) := by
    have seq := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact (b i))
      (inferInstanceAs (Mono (kernel.ι (b i)))) (epi i)
    exact (congrArg (dimensionCharacter k) (of_shortExact _ seq)).trans
      ((map_add _ _ _).trans (congrArg (_ + ·) (q.fpDim_map k (P.obj i))))
  have same (i : I) : dD (of (a i).rep) = dC (of i.rep) := by
    rw [of_iso (e i)]
    exact q.fpDim_map k _
  let f (i : I) := dC (of i.rep) * dC (of (P.obj i))
  let g (j : J) := dD (of j.rep) * dD (of (Q.obj j))
  have pos (j : J) : 0 < g j := mul_pos (fpDim_of_pos k _ (Simple.not_isZero _))
    (fpDim_of_pos k _ ((Q.isCover j).indecomposable k).1)
  have le (i : I) : f i ≤ g (a i) := by
    dsimp only [f, g]
    rw [same, split]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (fpDim_of_nonneg k _))
      (fpDim_of_nonneg k _)
  rw [global_dimension_sum k P, global_dimension_sum k Q]
  obtain ⟨bound, equality⟩ := sum_comparison a f g pos le
  refine ⟨bound, fun h => ?_⟩
  obtain ⟨surj, eq⟩ := equality h
  apply dominant_of_covers k F Q
  intro j
  obtain ⟨i, rfl⟩ := surj j
  have z : IsZero (kernel (b i)) := by
    by_contra hn
    have lt : f i < g (a i) := by
      dsimp only [f, g]
      rw [same, split]
      exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ (fpDim_of_pos k _ hn))
        (fpDim_of_pos k _ (Simple.not_isZero _))
    exact lt.ne (eq i)
  have := Preadditive.mono_of_isZero_kernel (b i) z
  have := isIso_of_mono_of_epi (b i)
  exact ⟨_, ⟨(asIso (b i)).symm⟩⟩

include q simple in
/-- For a fully faithful quasi-tensor functor carrying simples to simples,
the dimension bound is an equality precisely for equivalences. -/
theorem injectiveDimension_of_simple :
    FiniteTensorCategory.globalFPDim k C ≤ FiniteTensorCategory.globalFPDim k D ∧
    (FiniteTensorCategory.globalFPDim k C = FiniteTensorCategory.globalFPDim k D ↔
      F.IsEquivalence) := by
  obtain ⟨le, dom⟩ := q.dimension_bound_of_simple k simple
  refine ⟨le, fun h => (q.surjectiveDimension k (dom h)).2.mp h, fun e => ?_⟩
  have dominant : IsDominant F := fun Y =>
    ⟨F.objPreimage Y, _, 𝟙 _, (F.objObjPreimageIso Y).hom, inferInstance, inferInstance⟩
  exact (q.surjectiveDimension k dominant).2.mpr e

end CatLib.QuasiTensorStructure

namespace CatLib
open CategoryTheory FiniteTensorCategory

/-- EGNO 6.3.3. A full tensor functor between finite tensor categories
cannot decrease global Frobenius–Perron dimension. Equality detects equivalences. -/
theorem IsTensorFunctor.injectiveDimension (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [F.Full] :
    globalFPDim k C ≤ globalFPDim k D ∧
      (globalFPDim k C = globalFPDim k D ↔ F.IsEquivalence) :=
  (IsTensorFunctor.toQuasiTensorStructure k F).injectiveDimension_of_simple k
    (fun X _ => IsTensorFunctor.simple_obj_of_full k F X)

end CatLib
