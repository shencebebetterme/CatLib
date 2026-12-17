/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:26:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DoubleCosetIndex
public import CatLib.FusionCategory.Frobenius.LinkingMass
public import CatLib.FusionCategory.GoodReduction.Dimension
public import CatLib.FusionCategory.Frobenius.LocalOrbitSummands

/-! # Categorical double-coset masses (Corollary 10.6)

Duality interchanges the denominators without a pivotal structure.
Induction is needed only for one-sided orbits of simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita
open scoped Classical MonoidalCategory CatLib.SerreSubcategory MonoidalLeftAction
attribute [local instance] ClosedSimpleClasses.fusionCategory blockFusion diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (D E : ClosedSimpleClasses ℂ C)

local notation "I" => SimpleClass C

/-- Intrinsic categorical mass, with no choice of pivotal structure. -/
def categoricalMass (s : Finset I) : ℂ :=
  ∑ i ∈ s, squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i)

theorem categoricalMass_subcategory :
    categoricalMass (Finset.univ.filter D.mem) = D.categoricalDim := by
  rw [D.categoricalDim_eq_sum (simpleDoubleDualIso ℂ)]
  exact Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter D.mem ↔ D.mem i)
    (fun i => squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i))

theorem doubleCoset_dual_categoricalMass (X : C) :
    categoricalMass (doubleCoset D E X) = categoricalMass (doubleCoset E D (Xᘁ : C)) := by
  unfold categoricalMass
  refine Finset.sum_equiv (fusionDualClass_involutive (C := C) ℂ).toPerm
    (fun _ => (doubleCoset_dual_iff D E).symm) fun i _ => ?_
  let := simple_rightDual ℂ i.rep
  let r : (fusionDualClass ℂ i).rep ≅ (i.repᘁ : C) := SimpleClass.repOfIso _
  rw [← pairingNorm_reverse, pairingNorm_swap]
  exact pairingNorm_eq_of_iso ℂ _ _ r _

theorem stable_categoricalMass {s : Finset I} (hs : s.Nonempty)
    (stableSet : let := RestrictAction.action D.property.ι C
                 IsActionStableSet D.Category (s : Set I))
    (one : ∀ i : I, IsIntegral ℤ (categoricalMass (component D i.rep) / D.categoricalDim)) :
    IsIntegral ℤ (categoricalMass s / D.categoricalDim) := by
  obtain ⟨t,J,_,r⟩ := stable_partition D (fun i => squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i))
    hs stableSet
  rw [categoricalMass, r, Finset.sum_div]
  exact IsIntegral.sum _ fun i _ => one (J i)

theorem component_iff (X : C) [Simple X] (i : I) :
    i ∈ component D X ↔ ∃ R : C, D.property R ∧ Nonempty (Retract i.rep (R ⊗ X)) := by
  let := regularLinearModuleCategory (C := C) ℂ
  let := RestrictAction.action D.property.ι C
  let := restriction_linear (M := C) D
  rw [component, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    orbit_iff_retract D.Category (IsMultifusionCategory.semisimple (k := ℂ)) X]
  exact ⟨fun ⟨R,r⟩ => ⟨R.obj,R.property,r⟩, fun ⟨R,h,r⟩ => ⟨⟨R,h⟩,r⟩⟩

theorem categoricalMass_of_pseudoUnitary (pu : IsPseudoUnitary C) (s : Finset I) :
    categoricalMass s = (fpMass s : ℂ) := by
  simp [categoricalMass, fpMass, squaredNorm_eq_fpDim_sq pu]

/-- In a pseudo-unitary category the categorical conclusion already
follows unconditionally from the FP index theorem. -/
theorem corollary10_6_pseudoUnitary (pu : IsPseudoUnitary C) (X : C) [Simple X]
    (H : ClosedSimpleClasses ℂ C) (h : H = D ∨ H = E) :
    IsIntegral ℤ (categoricalMass (doubleCoset D E X) / H.categoricalDim) := by
  rw [← categoricalMass_subcategory H, categoricalMass_of_pseudoUnitary pu,
    categoricalMass_of_pseudoUnitary pu, show fpMass (Finset.univ.filter H.mem) = H.fpDim from H.fpDim_eq_sum.symm,
    ← Complex.ofReal_div]
  exact (corollary10_6_fp D E X H h).1.map (IsScalarTower.toAlgHom ℤ ℝ ℂ)

section Transport
open LocalBlock
variable {A : Type*} [Category.{0} A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    (B : C ≌ Block u u) [B.functor.Monoidal] [B.functor.Linear ℂ]

/-- Compute any subsum of intrinsic norms in a diagonal corner. -/
theorem categoricalMass_diagonal (P : ObjectProperty A) [P.IsStableUnderRetracts]
    (hp : P ≤ block u u) (s : Finset I)
    (h : ∀ i : I, i ∈ s ↔ P (B.functor.obj i.rep).obj) :
    categoricalMass s = restrictedDimension u u P := by
  let := SimpleClass.fintype ℂ (Block u u)
  let : B.functor.Additive := Functor.additive_of_preserves_binary_products _
  let q := SimpleClass.equivOfEquivalence B
  let t (i : SimpleClass (Block u u)) : i.rep.obj ≅ (doubleDual A).obj i.rep.obj :=
    (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) i.rep.obj).some
  have eq : s = Finset.univ.filter (fun i => i ∈ s) := by ext; simp
  rw [restricted_sum u u P hp t, categoricalMass, eq, Finset.sum_filter]
  refine Fintype.sum_equiv q _ _ fun i => ?_
  let e : (q i).rep ≅ B.functor.obj i.rep := SimpleClass.mapRepIso B.functor i
  refine if_congr ((h i).trans (iff_of_iso P ((block u u).ι.mapIso e)).symm) ?_ rfl
  let := simple_obj B.functor i.rep
  let m := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ))
    (B.functor.obj i.rep)).some
  let r := simpleDoubleDualIso ℂ (q i)
  exact (squaredNormOfIso_map ℂ B.functor (simpleDoubleDualIso ℂ i) m).symm.trans
    ((squaredNormOfIso_congr ℂ e r m).symm.trans (diagonal_norm _ r (t (q i))))

variable [Fintype (SimpleClass (Block u u))] (T : ClosedSimpleClasses ℂ (Block u u))
    (ht : ∀ R, T.property (B.functor.obj R) ↔ D.property R)

include ht in
omit [B.functor.Linear ℂ] in
theorem component_diagonal (J : C) [Simple J] (i : I) :
    i ∈ component D J ↔ LocalTrace.orbit (LocalTrace.underlying T)
      (B.functor.obj J).obj (B.functor.obj i.rep).obj := by
  let G := B.functor ⋙ (block u u).ι
  let b (R : C) := (block u u).ι.mapIso (Functor.Monoidal.μIso B.functor R J)
  rw [component_iff]
  constructor
  · rintro ⟨R,h,⟨r⟩⟩
    exact ⟨_,⟨(B.functor.obj R).property,(ht R).mpr h⟩,
      ⟨(r.map G).trans (.ofIso (b R).symm)⟩⟩
  rintro ⟨S,⟨p,h⟩,⟨r⟩⟩
  let Y : Block u u := ⟨S,p⟩
  let R := B.inverse.obj Y
  let d := B.counitIso.app Y
  have a : D.property R := (ht R).mp (T.isTensor.of_iso d.symm h)
  let f : S ⊗ (B.functor.obj J).obj ≅ G.obj (R ⊗ J) :=
    whiskerRightIso ((block u u).ι.mapIso d.symm) _ ≪≫ b R
  let l : Retract (G.obj i.rep) (G.obj (R ⊗ J)) := r.trans (.ofIso f)
  refine ⟨R,a,⟨⟨G.preimage l.i, G.preimage l.r, ?_⟩⟩⟩
  apply G.map_injective
  simp

include ht in
theorem component_factor_of_generator (J : C) [Simple J]
    (X : Block u v) [Simple X] (F : Block v u)
    (e : (B.functor.obj J).obj ≅ X.obj ⊗ F.obj)
    (a : homObj X X ≅ (T.supportedPart (homObj (B.functor.obj J) (B.functor.obj J))).obj) :
    Simple F ∧ categoricalMass (component D J) / D.categoricalDim = LocalBlock.squared v u F.obj := by
  let := simple_obj B.functor J
  have hd : D.categoricalDim = T.categoricalDim := by
    rw [← categoricalMass_subcategory D, ← restricted_diagonal u T]
    refine categoricalMass_diagonal B _ (fun _ h => h.choose) _ ?_
    intro i
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), ← D.simple_rep, ← ht]
    exact ⟨fun h => ⟨(B.functor.obj i.rep).property,h⟩,fun h => h.choose_spec⟩
  have hp : LocalTrace.underlying T ≤ block u u := fun _ h => h.choose
  rw [hd, categoricalMass_diagonal B _ (LocalTrace.orbit_supported hp (B.functor.obj J).property)
    _ (component_diagonal D B T ht J)]
  obtain ⟨s,eq,_⟩ := proposition10_3_linking T X F (B.functor.obj J) e a
  exact ⟨s,eq⟩

end Transport

open LocalBlock

/-- A realization of the induced generator for a regular orbit.
Only object data is requested. Simplicity of F, full faithfulness on
the orbit and all scalar comparisons are conclusions. -/
def HasRegularGenerator (J : C) : Prop :=
  ∃ (A : Type 1) (_ : Category.{0} A) (_ : MultifusionCategory ℂ A)
    (U V : A) (_ : Simple U) (_ : Simple V) (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
    (B : C ≌ Block u u) (_ : B.functor.Monoidal) (_ : B.functor.Linear ℂ)
    (_ : Fintype (SimpleClass (Block u u))) (T : ClosedSimpleClasses ℂ (Block u u)),
    (∀ R, T.property (B.functor.obj R) ↔ D.property R) ∧
    ∃ (X : Block u v) (F : Block v u), Simple X ∧
      Nonempty ((B.functor.obj J).obj ≅ X.obj ⊗ F.obj) ∧
      Nonempty (homObj X X ≅ (T.supportedPart (homObj (B.functor.obj J) (B.functor.obj J))).obj)

theorem component_integral (i : I) (h : HasRegularGenerator D i.rep) :
    IsIntegral ℤ (categoricalMass (component D i.rep) / D.categoricalDim) := by
  obtain ⟨A,c,m,U,V,s,t,u,v,B,b,l,fin,T,ht,X,F,sx,⟨e⟩,⟨a⟩⟩ := h
  obtain ⟨sf,eq⟩ := component_factor_of_generator D B T ht i.rep X F e a
  let := simple_underlying v u F
  rw [eq]
  exact squared_integral v u F.property

/-- Categorical part of Corollary 10.6, using induction only for
the chosen denominator. Dualization handles the right action. -/
theorem corollary10_6_categorical (X : C) [Simple X] (H : ClosedSimpleClasses ℂ C)
    (h : H = D ∨ H = E) (ind : ∀ i : I, HasRegularGenerator H i.rep) :
    IsIntegral ℤ (categoricalMass (doubleCoset D E X) / H.categoricalDim) := by
  have one := fun i => component_integral H i (ind i)
  rcases h with rfl | rfl
  · exact stable_categoricalMass H (doubleCoset_nonempty H E X) (doubleCoset_stable H E X) one
  let := simple_rightDual ℂ X
  rw [doubleCoset_dual_categoricalMass]
  exact stable_categoricalMass H (doubleCoset_nonempty H D _) (doubleCoset_stable H D _) one

end CatLib.Frobenius.Local
