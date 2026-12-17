/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:11:17 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.ProbeDimension
public import CatLib.RepresentationTheory.OrientedBrauer.FiniteHom

/-! # Polynomial growth after sums and splitting idempotents

Cyclicity of trace expresses the dimension for an arbitrary retract
as the sum of the traces on the individual words of a presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits Idempotents AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] {t : k} {σ : Option k}
local notation "I" => inclusion (Word t σ)

/-- The test objects in the completed category. -/
abbrev test (t : k) (σ : Option k) (n : ℕ) : Completed t σ :=
  (inclusion (Word t σ)).obj (probe t σ n)

/-- The embedding of words stays fully faithful as a linear functor. -/
def inclusionEquiv (X Y : Word t σ) : (X ⟶ Y) ≃ₗ[k] ((I).obj X ⟶ (I).obj Y) :=
  LinearEquiv.ofBijective ((I).mapLinearMap k) ⟨(I).map_injective, (I).map_surjective⟩

theorem trace_embed (X Y : Word t σ) (p : Y ⟶ Y) :
    LinearMap.trace k _ (Linear.rightComp k ((I).obj X) ((I).map p)) =
      LinearMap.trace k _ (Linear.rightComp k X p) := by
  have h : Linear.rightComp k ((I).obj X) ((I).map p) =
      (inclusionEquiv X Y).conj (Linear.rightComp k X p) := by
    apply LinearMap.ext
    intro f
    obtain ⟨g,rfl⟩ := (inclusionEquiv X Y).surjective f
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact ((I).map_comp g p).symm
  rw [h, LinearMap.trace_conj']

theorem finrank_test (t : k) (s : Standard σ) (n : ℕ) :
    Module.finrank k (test t σ n ⟶ (inclusion (Word t σ)).obj (𝟙_ _)) = matchingCount (dualColor σ) n :=
  (inclusionEquiv (probe t σ n) (𝟙_ _)).finrank_eq.symm.trans (finrank_probe t s n)

theorem test_zero (t : k) (σ : Option k) :
    test t σ 0 = (inclusion (Word t σ)).obj (𝟙_ _) := by
  unfold test
  rw [probe_zero]

/-- A retract presentation of an object by a finite family of words. -/
theorem exists_word_retract (Z : Completed t σ) :
    ∃ (p : ∀ i, Z ⟶ (I).obj (Z.X.X i)) (r : ∀ i, (I).obj (Z.X.X i) ⟶ Z),
      ∑ i, p i ≫ r i = 𝟙 Z := by
  let V := fun i => (I).obj (Z.X.X i)
  let e : (toKaroubi (Mat_ (Word t σ))).obj Z.X ≅ ⨁ V :=
    Mat_.additiveObjIsoBiproduct (toKaroubi (Mat_ (Word t σ))) Z.X
  let p (i : Z.X.ι) : Z ⟶ V i := Z.retract.i ≫ e.hom ≫ biproduct.π V i
  let r (i : Z.X.ι) : V i ⟶ Z := biproduct.ι V i ≫ e.inv ≫ Z.retract.r
  refine ⟨p,r,?_⟩
  simp only [p,r,Category.assoc,← Preadditive.comp_sum]
  have aux : (∑ i, biproduct.π V i ≫ biproduct.ι V i ≫ e.inv ≫ Z.retract.r) =
      (∑ i, biproduct.π V i ≫ biproduct.ι V i) ≫ e.inv ≫ Z.retract.r := by
    simp only [Preadditive.sum_comp,Category.assoc]
  rw [aux,biproduct.total,Category.id_comp,e.hom_inv_id_assoc,Z.retract.retract]

theorem finrank_retract {Z W : Completed t σ} {ι : Type} [Fintype ι] {V : ι → Completed t σ}
    (p : ∀ i, Z ⟶ V i) (r : ∀ i, V i ⟶ Z) (h : ∑ i, p i ≫ r i = 𝟙 Z) :
    (Module.finrank k (W ⟶ Z) : k) =
      ∑ i, LinearMap.trace k _ (Linear.rightComp k W (r i ≫ p i)) := by
  have eq : (LinearMap.id : Module.End k (W ⟶ Z)) =
      ∑ i, Linear.rightComp k W (r i) ∘ₗ Linear.rightComp k W (p i) := by
    apply LinearMap.ext
    intro f
    rw [LinearMap.sum_apply]
    change f = ∑ i, (f ≫ p i) ≫ r i
    simp only [Category.assoc,← Preadditive.comp_sum,h,Category.comp_id]
  rw [← LinearMap.trace_id,eq,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_comp_comm']
  congr 1
  apply LinearMap.ext
  intro f
  exact Category.assoc f (r i) (p i)

theorem polynomial_dimension [CharZero k] (s : Standard σ) (Z : Completed t σ) :
    PolynomialSequence (fun n => (Module.finrank k (test t σ n ⟶ Z) : k) /
      (matchingCount (dualColor σ) n : k)) := by
  obtain ⟨p,r,h⟩ := exists_word_retract Z
  simp_rw [finrank_retract p r h, Finset.sum_div]
  apply PolynomialSequence.sum
  intro i
  obtain ⟨f,hf⟩ := (I).map_surjective (r i ≫ p i)
  simp_rw [← hf, test, trace_embed]
  exact polynomial_trace s f

end CatLib.OrientedBrauer
