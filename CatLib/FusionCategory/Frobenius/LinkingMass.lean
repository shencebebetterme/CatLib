/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:23:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinkingOrbit

/-! # The common integral factor of a component (10.5) -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory FusionCenter BlockMorita Limits
open scoped Classical MonoidalCategory CatLib.SerreSubcategory
attribute [local instance] blockFusion Local.diagonalPreadditive ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V W : A} [Simple U] [Simple V] [Simple W]
    {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)} {w : Retract W (𝟙_ A)}
    [Fintype (SimpleClass (Block u u))] (E : ClosedSimpleClasses ℂ (Block u u))
    (X : Block u v) (F : Block v w) (J : Block u w)
    (e : J.obj ≅ X.obj ⊗ F.obj) (a : homObj X X ≅ (E.supportedPart (homObj J J)).obj)

local notation "O" => LocalTrace.orbit (LocalTrace.underlying E)

include e a in
/-- The bijection on simple constituents is induced by composition. -/
theorem orbit_equiv [Simple F] :
    ∃ b : RestrictedLabels (O X.obj) ≃ RestrictedLabels (O J.obj),
      ∀ i, Nonempty ((b i).val.rep ≅ i.val.rep ⊗ F.obj) := by
  let s (i : RestrictedLabels (O X.obj)) : Simple (i.val.rep ⊗ F.obj) :=
    orbit_simple F E X J e a i.property
  let f (i : RestrictedLabels (O X.obj)) : RestrictedLabels (O J.obj) :=
    ⟨SimpleClass.of (i.val.rep ⊗ F.obj), (O J.obj).prop_of_retract
      (Retract.ofIso (SimpleClass.repOfIso _)) (orbit_map F E X J e i.property)⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,fun i => ⟨SimpleClass.repOfIso _⟩⟩
  · intro i j h
    obtain ⟨r⟩ := SimpleClass.of_eq_iff.mp (congrArg Subtype.val h :
      SimpleClass.of (i.val.rep ⊗ F.obj) = SimpleClass.of (j.val.rep ⊗ F.obj))
    apply Subtype.ext
    simpa using SimpleClass.of_eq_iff.mpr (orbit_reflects_iso F E X J e a i.property j.property r)
  · intro j
    obtain ⟨Y,hY,h,⟨r⟩⟩ := orbit_lift F E X J e a j.property
    let i : RestrictedLabels (O X.obj) := ⟨SimpleClass.of Y,
      (O X.obj).prop_of_retract (Retract.ofIso (SimpleClass.repOfIso Y)) h⟩
    let : Simple ((SimpleClass.of Y).rep ⊗ F.obj) := s i
    refine ⟨i,Subtype.ext ?_⟩
    exact (SimpleClass.of_eq_iff.mpr
      ⟨whiskerRightIso (SimpleClass.repOfIso Y) F.obj ≪≫ r.symm⟩).trans (SimpleClass.of_rep _)

omit [Fintype (SimpleClass (Block u u))] in
private theorem sum_labels (P : ObjectProperty A) :
    let := SimpleClass.fintype ℂ A
    restrictedDimension u v P = ∑ i : RestrictedLabels P, squared u v i.val.rep := by
  let := SimpleClass.fintype ℂ A
  unfold restrictedDimension
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter (fun i : SimpleClass A =>
    P i.rep) ↔ P i.rep) (blockNorm ℂ u v)

include e a in
/-- The categorical mass of the entire orbit, from the generator alone. -/
theorem orbit_product [Simple X] [Simple J] :
    restrictedDimension u w (O J.obj) = E.categoricalDim * squared v w F.obj := by
  let := simple_factor X F J e
  let := simple_underlying v w F
  let := SimpleClass.fintype ℂ A
  have mem := E.isTensor.of_iso a.symm (E.supportedPart (homObj J J)).supported
  obtain ⟨b,h⟩ := orbit_equiv E X F J e a
  rw [categoricalDim_orbit X E mem, sum_labels, sum_labels, Finset.sum_mul]
  refine (Fintype.sum_equiv b _ _ ?_).symm
  intro i
  have he : LocalTrace.underlying E ≤ block u u := fun _ h => h.choose
  exact (squared_product u v w (LocalTrace.orbit_supported he X.property _ i.property)
    F.property (h i).some).symm

include e a in
/-- Proposition 10.3 in a linking category. Given the generator X of
the induced module with its prescribed internal end and value J, this
proves simplicity, (10.5), nonvanishing and divisibility for every K. -/
theorem proposition10_3_linking [Simple X] [Simple J] :
    Simple F ∧
    restrictedDimension u w (O J.obj) / E.categoricalDim = squared v w F.obj ∧
    squared v w F.obj ≠ 0 ∧ IsIntegral ℤ (squared v w F.obj) ∧
    ∀ K : A, [Simple K] → O J.obj K →
      IsIntegral ℤ (squared u w K / squared v w F.obj) ∧
      ∃ Y : A, Simple Y ∧ O X.obj Y ∧ Nonempty (K ≅ Y ⊗ F.obj) ∧
        squared u w K / squared u v Y = squared v w F.obj := by
  let := simple_factor X F J e
  let := simple_underlying v w F
  refine ⟨inferInstance, ?_, squared_ne_zero v w F.property, squared_integral v w F.property, ?_⟩
  · have ne : E.categoricalDim ≠ 0 := by
      let := SimpleClass.fintype ℂ E.Category
      rw [E.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)]
      exact categoricalDimOfIso_ne_zero ℂ _
    rw [orbit_product E X F J e a, mul_div_cancel_left₀ _ ne]
  intro K _ hk
  obtain ⟨Y,hY,hy,⟨r⟩⟩ := orbit_lift F E X J e a hk
  have he : LocalTrace.underlying E ≤ block u u := fun _ h => h.choose
  have p := LocalTrace.orbit_supported he X.property _ hy
  rw [squared_product u v w p F.property r, mul_div_cancel_right₀ _ (squared_ne_zero v w F.property)]
  exact ⟨squared_integral u v p,Y,hY,hy,⟨r⟩,mul_div_cancel_left₀ _ (squared_ne_zero u v p)⟩

end CatLib.Frobenius.LocalBlock
