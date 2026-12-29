/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:59:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ScaleIso
public import CatLib.CategoryTheory.Monoidal.ComponentCompatibility
public import CatLib.FusionCategory.Fibonacci.Equations
public import CatLib.FusionCategory.Finiteness.Transformations

/-!
# The comparison component at a Fibonacci object

An automorphism fixing the generator up to isomorphism has a unique
normalization preserving its trivalent vertex. The off-diagonal entry
of the associator then forces compatibility with the vacuum channel.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Split
open CategoryTheory MonoidalCategory MonoidalComparison Functor.LaxMonoidal
open scoped goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A : C} [Simple A]
    (S : Split A) {F : C ⥤ C} [F.Monoidal] [F.Additive] [F.Linear ℂ]

omit [F.Additive] [F.Linear ℂ] in
theorem normalized (dim : fusionFPDim ℂ A = φ) (j : A ≅ F.obj A) :
    ∃ i : A ≅ F.obj A, Compatible i (tensor i i) S.tr := by
  obtain ⟨z,h⟩ := S.tr_span dim (j.hom ≫ F.map S.tr ≫ (tensor j j).inv)
  have eq : j.hom ≫ F.map S.tr = z • (S.tr ≫ (tensor j j).hom) := by
    have p := congrArg (· ≫ (tensor j j).hom) h
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Linear.smul_comp] using p
  have nz : z ≠ 0 := by
    intro zero
    rw [zero,zero_smul] at eq
    have p := congrArg (· ≫ F.map S.mul) eq
    simp only [Category.assoc,← F.map_comp,S.tr_mul,F.map_id,Category.comp_id,Limits.zero_comp] at p
    exact id_nonzero A (by simpa [p] using j.hom_inv_id.symm)
  refine ⟨scaleIsoByUnit (Units.mk0 z nz) j,?_⟩
  unfold Compatible
  change S.tr ≫ ((z • j.hom) ⊗ₘ (z • j.hom)) ≫ μ F A A = (z • j.hom) ≫ F.map S.tr
  rw [Linear.smul_comp,eq,tensor_hom]
  simp only [MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul]

theorem cup_of_tr [BraidedCategory C] (dim : fusionFPDim ℂ A = φ)
    {i : A ≅ F.obj A} (h : Compatible i (tensor i i) S.tr) :
    Compatible (Functor.Monoidal.εIso F) (tensor i i) S.cup := by
  have hl : Compatible i (tensor (tensor i i) i) S.ll := h.comp (h.right i)
  have hr : Compatible i (tensor (tensor i i) i) S.rr :=
    h.comp ((h.left i).comp (Compatible.associator i i i).inv)
  obtain ⟨D⟩ := S.data dim
  have cl : Compatible i (tensor (tensor i i) i) S.l := by
    unfold Compatible at *
    rw [D.stay,Preadditive.add_comp,Linear.smul_comp,Linear.smul_comp,F.map_add,
      F.map_smul,F.map_smul,Preadditive.comp_add,Linear.comp_smul,Linear.comp_smul,hl] at hr
    exact smul_right_injective _ D.solve.2.2.2.2 (add_right_cancel hr)
  let := faithful_tensorLeft_of_nonzero ℂ A (Simple.not_isZero _)
  let : (tensorRight A).Faithful := Functor.Faithful.of_iso
    (NatIso.ofComponents (fun X => β_ A X)
      (fun f => BraidedCategory.braiding_naturality_right A f) :
        tensorLeft A ≅ tensorRight A)
  exact Compatible.of_right ((Compatible.leftUnit i).cancel cl)

theorem square [BraidedCategory C] (dim : fusionFPDim ℂ A = φ) (e : 𝟭 C ≅ F)
    (u : e.app (𝟙_ C) = Functor.Monoidal.εIso F)
    (h : Compatible (e.app A) (tensor (e.app A) (e.app A)) S.tr) : At e A A := by
  have cu := S.cup_of_tr dim h
  rw [← u] at cu
  have onCup := Eq.trans (naturality e S.cup) (Eq.symm cu)
  have onTr := Eq.trans (naturality e S.tr) (Eq.symm h)
  apply Iso.ext
  rw [← Category.id_comp (e.app (A ⊗ A)).hom,
    ← Category.id_comp (tensor (e.app A) (e.app A)).hom]
  simp only [Functor.id_obj]
  rw [← S.total]
  simp only [Preadditive.add_comp,Category.assoc,onCup,onTr]

include S in
omit [Simple A] [F.Additive] [F.Linear ℂ] in
theorem square_left {Z : C} {e : 𝟭 C ≅ F}
    (u : e.app (𝟙_ C) = Functor.Monoidal.εIso F) (h : At e A Z) :
    At e (A ⊗ A) Z := by
  have same {X : C} (a : X ⟶ A ⊗ A) (p : At e X Z) :
      (a ▷ Z) ≫ (e.app ((A ⊗ A) ⊗ Z)).hom =
        (a ▷ Z) ≫ (tensor (e.app (A ⊗ A)) (e.app Z)).hom := by
    have q := naturality e (a ▷ Z)
    rw [show e.app (X ⊗ Z) = _ from p] at q
    exact Eq.trans q (Eq.symm ((naturality e a).right (e.app Z)))
  apply Iso.ext
  rw [← Category.id_comp (e.app ((A ⊗ A) ⊗ Z)).hom,
    ← Category.id_comp (tensor (e.app (A ⊗ A)) (e.app Z)).hom]
  simp only [Functor.id_obj]
  rw [S.resolve (𝟙 ((A ⊗ A) ⊗ Z))]
  simp only [Preadditive.add_comp,Category.assoc,same S.cup (At.unit u Z),same S.tr h]

end CatLib.Fibonacci.Split
