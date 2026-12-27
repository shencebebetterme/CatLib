/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The dimension of a finite presemisimple 2-category with a planar pivotal structure is not zero.
-/
public import CatLib.CategoryTheory.Bicategory.Biadjunction.Pivotal
public import CatLib.CategoryTheory.Bicategory.Presemisimple.HomDimUniform
public import CatLib.FusionCategory.Dimension.SquaredNorm.Positivity

@[expose] public section
open CatLib
/-!
# The dimension of a planar pivotal finite presemisimple 2-category

For a simple object `X` the two loops of the simple 1-endomorphisms of `X`, taken with the
biadjoint pairs of a planar pivotal structure, are characters of the fusion rules, and the rules
of the adjoint are transposed.  So the squared norm of a simple 1-endomorphism is an eigenvalue of
an integer Gram matrix: in characteristic zero it is positive in every embedding.  Hence the
dimension `∑ 1 / dim End x` over the components is not zero (Douglas and Reutter, Proposition
1.2.29).

## Main results

* `CategoryTheory.Bicategory.IsFinitePresemisimple.exists_monic_aeval_loops`
* `CategoryTheory.Bicategory.IsFinitePresemisimple.dim_ne_zero`
-/

universe w' w v u u₁

namespace CategoryTheory.Bicategory.IsFinitePresemisimple

open Limits

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]

variable {k : Type w'} [Field k] [∀ a b : C, Linear k (a ⟶ b)] [LocallyFiniteLinear k C]
  [hC : IsFinitePresemisimple k C] [IsAlgClosed k] {A B : C}

include hC in
/-- In characteristic zero the multiplicity spaces in the two directions have one dimension. -/
theorem finrank_hom_comm [CharZero k] (u s : A ⟶ B) [Simple s] :
    Module.finrank k (u ⟶ s) = Module.finrank k (s ⟶ u) := by
  classical
  have := isPresemisimple_hom (k := k) A B
  obtain ⟨x, ⟨e⟩⟩ := CatLib.SimpleClass.exists_iso_rep s inferInstance
  obtain ⟨D⟩ := SimpleDecomposition.nonempty (s := fun x : CatLib.SimpleClass (A ⟶ B) => x.rep)
    CatLib.SimpleClass.exists_iso_rep u
  have := (hC.isFiniteSemisimple A B).finiteDimensional_hom u x.rep
  have := (hC.isFiniteSemisimple A B).finiteDimensional_hom x.rep u
  have hinj : ∀ i l : CatLib.SimpleClass (A ⟶ B), Nonempty (i.rep ≅ l.rep) → i = l :=
    fun i l h => CatLib.SimpleClass.eq_of_nonempty_rep_iso h
  have hsc : ∀ (i : CatLib.SimpleClass (A ⟶ B)) (φ : i.rep ⟶ i.rep), ∃ c : k, φ = c • 𝟙 i.rep :=
    fun i φ => exists_eq_smul_id i.rep φ
  have key : Module.finrank k (u ⟶ x.rep) = Module.finrank k (x.rep ⟶ u) := by
    refine Nat.cast_injective (R := k) (smul_left_injective k (id_nonzero x.rep) ?_)
    change (_ : k) • 𝟙 x.rep = _ • 𝟙 x.rep
    rw [← LinearMap.trace_one k (u ⟶ x.rep), ← LinearMap.trace_one k (x.rep ⟶ u),
      D.trace_smul_eq_sum_hom_to (fun i => CatLib.SimpleClass.simple_rep i) hinj hsc (fun i => 1) x,
      D.trace_smul_eq_sum_hom_from (fun i => CatLib.SimpleClass.simple_rep i) hinj hsc (fun i => 1) x]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [(Linear.homCongr k (Iso.refl u) e).finrank_eq, key,
    (Linear.homCongr k e (Iso.refl u)).finrank_eq]

variable [CharZero k] (P : PlanarPivotal C)

omit [CharZero k] in
include hC in
/-- The loop on the source of a compatible pair is the sum of the multiplicities of the simple
1-morphisms times their loops. -/
theorem endScalar_sourceLoop_eq_sum_finrank [Fintype (CatLib.SimpleClass (A ⟶ B))] (hA : IsSimple A)
    {u : A ⟶ B} {u' : B ⟶ A} {β : Biadjunction u u'} (hβ : β.IsPivotal P) :
    endScalar k β.sourceLoop = ∑ x : CatLib.SimpleClass (A ⟶ B),
      (Module.finrank k (u ⟶ x.rep) : k) *
        endScalar k (P.biadjunction x.rep).sourceLoop := by
  rw [endScalar_sourceLoop_eq_sum (fun x : CatLib.SimpleClass (A ⟶ B) => CatLib.SimpleClass.simple_rep x)
    (fun i l h => CatLib.SimpleClass.eq_of_nonempty_rep_iso h)
    CatLib.SimpleClass.exists_iso_rep (fun x => P.biadjunction x.rep) hA β]
  refine Finset.sum_congr rfl fun x _ => congrArg (· * _) ?_
  have := (hC.isFiniteSemisimple A B).finiteDimensional_hom u x.rep
  rw [← LinearMap.trace_one k (u ⟶ x.rep)]
  exact congrArg _ (LinearMap.ext fun φ => hβ.rotate_eq (P.isPivotal_biadjunction _) φ)

include hC in
/-- **The squared norm of a simple 1-endomorphism of a simple object is totally nonnegative.** -/
theorem exists_monic_aeval_loops (hA : IsSimple A) (x : CatLib.SimpleClass (A ⟶ A)) :
    ∃ p : Polynomial ℤ, p.Monic ∧
      Polynomial.aeval (endScalar k (P.biadjunction x.rep).sourceLoop *
        endScalar k (P.biadjunction x.rep).targetLoop) p = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z p = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  classical
  have := (hC.isFiniteSemisimple A A).finite_simpleClasses
  have := Fintype.ofFinite (CatLib.SimpleClass (A ⟶ A))
  let β := fun y : CatLib.SimpleClass (A ⟶ A) => P.biadjunction y.rep
  have hβ : ∀ y, (β y).IsPivotal P := fun y => P.isPivotal_biadjunction _
  let N : Matrix (CatLib.SimpleClass (A ⟶ A)) (CatLib.SimpleClass (A ⟶ A)) ℤ :=
    fun j l => (Module.finrank k (x.rep ≫ j.rep ⟶ l.rep) : ℤ)
  refine ⟨(N.transpose * N).charpoly, Matrix.charpoly_monic _, ?_,
    fun z hz => CatLib.exists_nonneg_of_aeval_gram N hz⟩
  rw [mul_comm]
  refine SquaredNorm.aeval_mul_charpoly_eq_zero N
    (fun j => endScalar k (β j).sourceLoop) (fun h => ?_) _ _ (fun j => ?_) fun l => ?_
  · exact endScalar_sourceLoop_ne_zero (k := k) hA (β x) (congrFun h x)
  · have := endScalar_sourceLoop_eq_sum_finrank (k := k) P hA ((hβ x).comp (hβ j))
    rw [endScalar_sourceLoop_comp (k := k) hA (β x) (β j)] at this
    simp only [N, Int.cast_natCast]
    rw [mul_comm (endScalar k (β x).sourceLoop)]
    exact this.symm
  · have := endScalar_sourceLoop_eq_sum_finrank (k := k) P hA ((hβ x).symm.comp (hβ l))
    rw [endScalar_sourceLoop_comp (k := k) hA (β x).symm (β l),
      Biadjunction.sourceLoop_symm] at this
    simp only [N, Int.cast_natCast]
    rw [mul_comm (endScalar k (β x).targetLoop)]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this.symm
    rw [finrank_hom_comm (k := k) (P.dual x.rep ≫ l.rep) j.rep,
      ← (Adjunction.homEquivLinear k (β x).leftAdj j.rep l.rep).finrank_eq]

include hC P in
/-- **The dimension of a finite presemisimple 2-category with a planar pivotal structure is not
zero**, over an algebraically closed field of characteristic zero, if it has a simple object. -/
theorem dim_ne_zero (hne : ∃ X : C, IsSimple X) : Bicategory.dim C k ≠ 0 := by
  classical
  have : Finite (SimpleComponents C) := by
    have := hC.finite_equivalenceClasses
    have := hC.presemisimple.isLocallySemisimple
    let f : (Quot fun X Y : {X : C // IsSimple X} =>
        Nonempty (Bicategory.Equivalence X.1 Y.1)) → SimpleComponents C :=
      Quot.lift (fun X => Quot.mk _ X) fun X Y h => by
        obtain ⟨e⟩ := h
        refine Quot.sound ⟨e.hom, fun hz => X.2.1 ?_⟩
        refine (IsLocallyAdditive.isZeroObject_iff_isZero_id X.1).2 ?_
        exact (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerRight e.inv hz).of_iso e.unit
    exact Finite.of_surjective f fun c => Quot.inductionOn c fun X => ⟨Quot.mk _ X, rfl⟩
  have := Fintype.ofFinite (SimpleComponents C)
  obtain ⟨X₀, hX₀⟩ := hne
  have : Nonempty (SimpleComponents C) := ⟨Quot.mk _ ⟨X₀, hX₀⟩⟩
  choose rep hrep using fun c : SimpleComponents C => Quot.exists_rep c
  have hfin : ∀ c, Finite (CatLib.SimpleClass ((rep c).1 ⟶ (rep c).1)) := fun c =>
    (hC.isFiniteSemisimple _ _).finite_simpleClasses
  let _ := fun c => Fintype.ofFinite (CatLib.SimpleClass ((rep c).1 ⟶ (rep c).1))
  have : ∀ c, Nonempty (CatLib.SimpleClass ((rep c).1 ⟶ (rep c).1)) := fun c =>
    have := hC.presemisimple.simple_id_of_isSimple (rep c).2
    ⟨CatLib.SimpleClass.of (𝟙 (rep c).1)⟩
  have hdim : ∀ c, componentDim k c = ∑ x : CatLib.SimpleClass ((rep c).1 ⟶ (rep c).1),
      endScalar k (P.biadjunction x.rep).sourceLoop *
        endScalar k (P.biadjunction x.rep).targetLoop := fun c => by
    conv_lhs => rw [← hrep c]
    rw [componentDim_mk, homDim_eq_sum_loops fun x => P.biadjunction x.rep]
  rw [Bicategory.dim, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun c _ => by rw [hdim c]]
  refine SquaredNorm.sum_inv_sum_ne_zero_of_nonneg_roots _ (fun c x => ?_)
    fun c x => exists_monic_aeval_loops P (rep c).2 x
  have := simple_of_biadjunction (k := k) (P.biadjunction x.rep)
  exact mul_ne_zero (endScalar_sourceLoop_ne_zero (rep c).2 _)
    (endScalar_sourceLoop_ne_zero (rep c).2 (P.biadjunction x.rep).symm)

end CategoryTheory.Bicategory.IsFinitePresemisimple
