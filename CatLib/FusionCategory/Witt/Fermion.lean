/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:27:57 +08:00
-/
module

public import CatLib.FusionCategory.BosonAlgebra
public import CatLib.FusionCategory.Pointed.SelfBraiding
public import CatLib.FusionCategory.Witt.SimplePairs
public import CatLib.FusionCategory.Witt.Condensation
public import CatLib.TensorCategory.Condensation.FreeBraiding

/-! # Condensing pairs of fermions

Two fermions in complementary braided factors have a bosonic product.
Condensing its order-two algebra preserves a fermion, obtained by free
local induction from either factor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits BraidedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- A tensor square root of the unit with negative self-braiding. -/
structure IsFermion {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] (f : C) : Prop where
  square : Nonempty (f ⊗ f ≅ 𝟙_ C)
  crossing : (β_ f f).hom = -𝟙 _

namespace IsFermion

theorem invertible {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] {f : C} (hf : IsFermion f) : IsTensorInvertible f :=
  ⟨f, hf.square, hf.square⟩

variable {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D] {f g : C}

theorem simple (hf : IsFermion f) : Simple f := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  exact hf.invertible.simple

theorem ne_unit (hf : IsFermion f) : ¬ Nonempty (f ≅ 𝟙_ C) := by
  rintro ⟨e⟩
  let := FusionCategory.simpleUnit (C := C) ℂ
  have h := braiding_naturality e.hom e.hom
  rw [hf.crossing, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id,
    Category.comp_id, Preadditive.neg_comp, Category.id_comp] at h
  have hn : e.hom ⊗ₘ e.hom ≠ 0 := by
    intro z
    exact id_nonzero (𝟙_ C) (by
      have a := (asIso (e.hom ⊗ₘ e.hom) ≪≫ λ_ (𝟙_ C)).inv_hom_id
      simpa [z] using a.symm)
  exact (by norm_num : (1 : ℂ) ≠ -1) (smul_left_injective ℂ hn (by simpa using h))

theorem map (hf : IsFermion f) (F : C ⥤ D) [F.Additive] [F.Braided] :
    IsFermion (F.obj f) := by
  obtain ⟨e⟩ := hf.square
  refine ⟨⟨Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm⟩, ?_⟩
  apply (cancel_mono (Functor.LaxMonoidal.μ F f f)).mp
  rw [← Functor.LaxBraided.braided, hf.crossing, Functor.map_neg]
  simp

theorem boson (hf : IsFermion f) (hg : IsFermion g) (h : Centralizes f g) :
    (β_ (f ⊗ g) (f ⊗ g)).hom = 𝟙 _ := by
  simpa using PointedBraiding.self_tensor f g (-1 : ℂ) (-1) 1
    (by simpa using hf.crossing) (by simpa using hg.crossing)
    (by simpa using (centralizes_iff_braiding g f).mp h.symm)

theorem tensor_square (hf : IsFermion f) (hg : IsFermion g) :
    Nonempty ((f ⊗ g) ⊗ f ⊗ g ≅ 𝟙_ C) := by
  obtain ⟨e⟩ := hf.square
  obtain ⟨d⟩ := hg.square
  let s : (f ⊗ g) ⊗ f ⊗ g ≅ (f ⊗ f) ⊗ g ⊗ g :=
    ⟨tensorμ f g f g, tensorδ f g f g, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  exact ⟨s ≪≫ asIso (e.hom ⊗ₘ d.hom) ≪≫ λ_ _⟩

theorem centralizes_sum {W : C} (b : Centralizes f W) :
    Centralizes f ((𝟙_ C) ⊞ W) := by
  have u := (Centralizes.unit_left f).symm
  let V := 𝟙_ C
  have total := (congrArg (tensorLeft f).map (biprod.total (X := V) (Y := W))).trans
    ((tensorLeft f).map_id _)
  simp only [Functor.map_add, Functor.map_comp] at total
  change (f ◁ (biprod.fst : V ⊞ W ⟶ V) ≫ f ◁ biprod.inl +
    f ◁ (biprod.snd : V ⊞ W ⟶ W) ≫ f ◁ biprod.inr) = 𝟙 (f ⊗ (V ⊞ W)) at total
  change (doubleBraiding f V).hom = 𝟙 _ at u
  change (doubleBraiding f W).hom = 𝟙 _ at b
  change (doubleBraiding f (V ⊞ W)).hom = 𝟙 _
  conv_lhs => rw [← Category.id_comp (doubleBraiding _ _).hom, ← total]
  simp only [Preadditive.add_comp, Category.assoc, ← doubleBraiding_naturality_right, b, u,
    Category.id_comp]
  exact total

theorem centralizes_algebra (hf : IsFermion f) (h : Centralizes f g) :
    Centralizes f ((𝟙_ C) ⊞ (f ⊗ g)) := by
  have s : Centralizes f f := by
    change (β_ f f).hom ≫ (β_ f f).hom = _
    simp [hf.crossing]
  have b := (s.tensor_left h.symm).symm
  exact centralizes_sum b

end IsFermion

namespace Witt
variable {X Y Z : Model ℂ}

def Model.HasFermion (X : Model ℂ) : Prop := ∃ f : X.C, IsFermion f

/-- Free local induction carries centralizing fermions to fermions. -/
theorem Model.condense_fermion (X : Model ℂ) (A : X.C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject ℂ A) {f : X.C}
    (hf : IsFermion f) (c : Centralizes f A) :
    (X.condense A h).HasFermion := by
  let := h.1.1
  let := LocalModules.braidedFusion ℂ A h
  let T := rightModuleMonad A
  let M : LocalModules A := ⟨T.free.obj f, (isLocalModule_free_iff A f).mpr c⟩
  obtain ⟨e⟩ := hf.square
  change ∃ M : LocalModules A, IsFermion M
  refine ⟨M, ⟨ObjectProperty.isoMk (IsLocalModule A) ?_⟩, ?_⟩
  · exact Functor.Monoidal.μIso T.free f f ≪≫ T.free.mapIso e ≪≫
      (Functor.Monoidal.εIso T.free).symm
  · apply ObjectProperty.hom_ext
    change RightModules.localCrossing _ _ M.property = -𝟙 (T.free.obj f ⊗ T.free.obj f)
    apply (cancel_epi (Functor.OplaxMonoidal.δ T.free f f)).mp
    have neg : T.free.map (-𝟙 (f ⊗ f)) = -𝟙 _ := by
      apply Monad.Algebra.Hom.ext
      change (-𝟙 (f ⊗ f)) ▷ A = -𝟙 _
      exact (tensorRight A).map_neg.trans (congrArg Neg.neg ((tensorRight A).map_id _))
    have a := RightModules.freeCotensorator_crossing A f f M.property
    rw [hf.crossing] at a
    erw [neg] at a
    erw [Preadditive.neg_comp, Category.id_comp] at a
    rw [Preadditive.comp_neg, Category.comp_id]
    exact a

theorem Product.ne_unit_of_fermions (p : Product X Y Z) {f : X.C} {g : Y.C}
    (hf : IsFermion f) (hg : IsFermion g) :
    ¬ Nonempty (p.F.obj f ⊗ p.G.obj g ≅ 𝟙_ Z.C) := by
  let := FusionCategory.simpleUnit (C := X.C) ℂ
  let := FusionCategory.simpleUnit (C := Y.C) ℂ
  let := hf.simple
  let := hg.simple
  obtain ⟨w, t⟩ := p.simplePairs
  let d (a : X.C) (b : Y.C) [Simple a] [Simple b] :
      (w (.of a, .of b)).rep ≅ p.F.obj a ⊗ p.G.obj b :=
    t _ _ ≪≫ asIso ((p.F.mapIso (SimpleClass.repOfIso a)).hom ⊗ₘ
      (p.G.mapIso (SimpleClass.repOfIso b)).hom)
  rintro ⟨e⟩
  let u := d (𝟙_ X.C) (𝟙_ Y.C) ≪≫ asIso
    ((Functor.Monoidal.εIso p.F).inv ⊗ₘ (Functor.Monoidal.εIso p.G).inv) ≪≫ λ_ _
  have he := SimpleClass.of_eq_iff.mpr ⟨d f g ≪≫ e ≪≫ u.symm⟩
  rw [SimpleClass.of_rep, SimpleClass.of_rep] at he
  exact hf.ne_unit (SimpleClass.of_eq_iff.mp (congrArg Prod.fst (w.injective he)))

end Witt
end CatLib
