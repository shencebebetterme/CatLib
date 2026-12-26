/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex
public import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Pi.Basic

@[expose] public section
/-! # Discrete spaces -/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon

/-- The discrete simplicial set on a type. -/
abbrev discreteSSet (T : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj T

/-- A discrete simplicial set is a Kan complex. -/
instance kanComplex_discreteSSet (T : Type u) : SSet.KanComplex (discreteSSet T) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have key : ∀ {p q : ℕ} (h : (⦋p⦌ : SimplexCategory) ⟶ ⦋q⦌)
      (g : Δ[q] ⟶ discreteSSet T),
      SSet.yonedaEquiv (SSet.stdSimplex.map h ≫ g) = SSet.yonedaEquiv g := by
    intro p q h g
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
    rw [Equiv.apply_symm_apply]
    rfl
  let v := fun j hj ↦ SSet.yonedaEquiv (f j hj)
  have hv : ∀ j k hj hk, v j hj = v k hk := by
    intro j k hj hk
    obtain _ | m := n
    · obtain rfl : j = k := by revert hj hk; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
      rfl
    ·
      wlog hjk : j < k generalizing j k
      · rcases (not_lt.1 hjk).eq_or_lt with h | h
        · subst h; rfl
        · exact (this k j hk hj h).symm
      have := congrArg SSet.yonedaEquiv (SSet.horn.isCompatible_iff f |>.1 hf j k hj hk hjk)
      exact ((key (SimplexCategory.δ _) _).symm.trans this).trans (key _ _)
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  refine ⟨SSet.yonedaEquiv.symm (v j₀ hj₀), fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  exact ((key (SimplexCategory.δ j) _).trans (Equiv.apply_symm_apply _ _)).trans (hv j₀ j hj₀ hj)

/-- The zeroth vertex of a simplex. -/
def firstVertex {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (x : X.obj a) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ a.unop 0).op x

/-- All vertices of a simplex lie in one component. -/
theorem π₀_mk_vertex {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (x : X.obj a)
    (j : (⦋0⦌ : SimplexCategory) ⟶ a.unop) :
    SSet.π₀.mk (X.map j.op x) = SSet.π₀.mk (firstVertex x) := by
  induction a using Opposite.rec with | _ a =>
  induction a using SimplexCategory.rec with | _ m =>
  refine (SSet.π₀.sound (SSet.Edge.mk
    (X.map (SimplexCategory.mkOfLe (n := m) 0 (j.toOrderHom 0) (Fin.zero_le _)).op x) ?_ ?_)).symm
  · rw [firstVertex, SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun h : (⦋0⦌ : SimplexCategory) ⟶ ⦋m⦌ ↦ X.map h.op x) ?_
    ext i; fin_cases i; rfl
  · rw [SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun h : (⦋0⦌ : SimplexCategory) ⟶ ⦋m⦌ ↦ X.map h.op x) ?_
    ext i; fin_cases i; rfl

/-- The map to a discrete space given by a function on path components. -/
def toDiscrete {X : SSet.{u}} {T : Type u} (φ : SSet.π₀ X → T) : X ⟶ discreteSSet T where
  app a := ↾fun x ↦ φ (SSet.π₀.mk (firstVertex x))
  naturality a b g := by
    ext x
    change φ (SSet.π₀.mk (firstVertex (X.map g x))) = φ (SSet.π₀.mk (firstVertex x))
    congr 1
    conv_lhs => rw [firstVertex, ← Functor.map_comp_apply]
    exact π₀_mk_vertex x (SimplexCategory.const _ _ 0 ≫ g.unop)

theorem toDiscrete_app_zero {X : SSet.{u}} {T : Type u} (φ : SSet.π₀ X → T) (x : X _⦋0⦌) :
    (toDiscrete φ).app _ x = φ (SSet.π₀.mk x) := by
  change φ (SSet.π₀.mk _) = _
  rw [firstVertex, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  simp

/-- Points of a discrete space in one component are equal. -/
theorem eq_of_π₀_mk_eq {T : Type u} {x y : (discreteSSet T) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : x = y := by
  have := congrArg (SSet.π₀.lift (X := discreteSSet T) (fun t ↦ t)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) h
  simpa using this

theorem evalVertex_ihomVertex {A Z : SSet.{u}} (u : A ⟶ Z) (x : A _⦋0⦌) :
    (evalVertex x Z).app _ (ihomVertex u) = u.app _ x := by
  have h : MonoidalClosed.curry (CartesianMonoidalCategory.fst A Δ[0] ≫ u) ≫
      CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) =
      CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫
        A ◁ MonoidalClosed.curry (CartesianMonoidalCategory.fst A Δ[0] ≫ u) := by
    ext <;> simp
  rw [ihomVertex, ← SSet.yonedaEquiv_comp, evalVertex, ← Category.assoc, h, Category.assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, SSet.const_comp, SSet.yonedaEquiv_const]

theorem evalVertex_eq_of_π₀_mk_eq {A : SSet.{u}} {T : Type u}
    {v w : ((ihom A).obj (discreteSSet T)) _⦋0⦌} (h : SSet.π₀.mk v = SSet.π₀.mk w)
    (x : A _⦋0⦌) : (evalVertex x _).app _ v = (evalVertex x _).app _ w :=
  eq_of_π₀_mk_eq (by rw [← SSet.mapπ₀_mk, h, SSet.mapπ₀_mk])

/-- A weak equivalence is bijective on path components. -/
theorem IsWeakEquivalence.bijective_mapπ₀ {A B : SSet.{u}} {f : A ⟶ B}
    (hf : IsWeakEquivalence f) : Function.Bijective (SSet.mapπ₀ f) := by
  refine ⟨fun c c' h ↦ ?_, fun c ↦ ?_⟩
  · induction c with | mk x =>
    induction c' with | mk x' =>
    by_contra hne
    let u : A ⟶ discreteSSet (ULift.{u} Prop) := toDiscrete fun d ↦ ⟨d = SSet.π₀.mk x⟩
    obtain ⟨d, hd⟩ := (hf _ (kanComplex_discreteSSet (ULift.{u} Prop))).2
        (SSet.π₀.mk (ihomVertex u))
    induction d with | mk v =>
    obtain ⟨w, rfl⟩ := ihomVertex_surjective v
    have key : ∀ z, w.app _ (f.app _ z) = u.app _ z := fun z ↦ by
      have := evalVertex_eq_of_π₀_mk_eq (by simpa using hd) z
      rwa [← NatTrans.comp_app_apply, pre_evalVertex, evalVertex_ihomVertex,
        evalVertex_ihomVertex] at this
    have hw : w.app _ (f.app _ x) = w.app _ (f.app _ x') :=
      eq_of_π₀_mk_eq (by
        rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk w]
        exact congrArg _ (by simpa using h))
    rw [key, key, toDiscrete_app_zero, toDiscrete_app_zero] at hw
    exact hne ((Eq.mp (congrArg ULift.down hw) rfl : SSet.π₀.mk x' = SSet.π₀.mk x)).symm
  · induction c with | mk y =>
    by_contra hne
    push Not at hne
    let u₁ : B ⟶ discreteSSet (ULift.{u} Prop) := toDiscrete fun d ↦ ⟨d = SSet.π₀.mk y⟩
    let u₂ : B ⟶ discreteSSet (ULift.{u} Prop) := toDiscrete fun _ ↦ ⟨False⟩
    have hu : f ≫ u₁ = f ≫ u₂ := by
      ext a z
      refine ULift.ext ?_
      change (SSet.π₀.mk _ = _) = False
      simp only [eq_iff_iff, iff_false]
      change ¬ SSet.π₀.mk (B.map _ (f.app a z)) = _
      rw [← NatTrans.naturality_apply, ← SSet.mapπ₀_mk]
      exact hne _
    have := (hf _ (kanComplex_discreteSSet (ULift.{u} Prop))).1
      (show SSet.mapπ₀ _ (SSet.π₀.mk (ihomVertex u₁)) = SSet.mapπ₀ _ (SSet.π₀.mk (ihomVertex u₂))
        by rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, hu])
    have := evalVertex_eq_of_π₀_mk_eq this y
    rw [evalVertex_ihomVertex, evalVertex_ihomVertex,
      toDiscrete_app_zero, toDiscrete_app_zero] at this
    exact Eq.mp (congrArg ULift.down this) rfl

end Canon
