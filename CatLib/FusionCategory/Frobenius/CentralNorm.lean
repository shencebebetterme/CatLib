/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:11:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralNormSource
public import CatLib.FusionCategory.Frobenius.CentralNormPresentation
public import CatLib.FusionCategory.Frobenius.CentralNormSums

/-! # Norms under a central functor, Proposition 6.1

Work in the marked target to retain a presentation even when objects
have multiple unrelated lifts. A word is an image with its presentation
and all the morphisms of the target are allowed. Dominance is needed
only to cover non-word objects in the scalar lifting application.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralNorm
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open SourceMark
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E] {q : PivotalStructure D}
    {p : PivotalStructure E} {w : AbsoluteValue k ℝ≥0}
    {F : D ⥤ E} [F.Monoidal]

variable [BraidedCategory D]

/-- Hypotheses on the source word norms. The uniform bound can be any
constant, and a sum need only be realized by one bounded presentation. -/
structure Hypotheses (q : PivotalStructure D) (w : AbsoluteValue k ℝ≥0)
    (r : Sizes D) : Prop extends Source q w r where
  assoc (X Y Z : D) : r (α_ X Y Z).hom ≤ 1 ∧ r (α_ X Y Z).inv ≤ 1
  left (X : D) : r (λ_ X).hom ≤ 1 ∧ r (λ_ X).inv ≤ 1
  right (X : D) : r (ρ_ X).hom ≤ 1 ∧ r (ρ_ X).inv ≤ 1
  cup (X : D) : r (η_ X (Xᘁ)) ≤ 1
  eval (X : D) : r (ε_ X (Xᘁ)) ≤ 1
  cap (X : D) : r (pivotalCap q X) ≤ 1
  cross (X Y : D) : r (β_ X Y).hom ≤ 1 ∧ r (β_ X Y).inv ≤ 1
  sums {m : ℕ} (U : Fin m → D) : ∃ A, ∃ e : A ≅ ⨁ U,
    (∀ j, r (biproduct.ι U j ≫ e.inv) ≤ 1) ∧ ∀ j, r (e.hom ≫ biproduct.π U j) ≤ 1

local notation "T" => SourceMark.tags (dual (k := k) F)

variable (F) (p) (w) in
/-- Equation (6.1) and its structural consequences. The two trace
inequalities express the uniform defect by testing against opposite
morphisms. The sum rule follows from the supplied bounded inclusions
and projections by `SumWord.blocks`. -/
structure Estimates (r : Sizes D) (s : WordNormBounds ((T).pivot p) (T).Word) : Prop where
  transfer : ∀ {X Y} (x : SourceMark F X) (y : SourceMark F Y) (a : x.src ⟶ y.src),
    s.size (InducedCategory.homMk (x.iso.inv ≫ F.map a ≫ y.iso.hom) :
      (T).word x ⟶ (T).word y) ≤ r a
  scalar : ∀ {X Y}, (T).Word X → (T).Word Y → ∀ (z : k) (f : X ⟶ Y),
    s.size (z • f) = w z * s.size f
  id : ∀ {X}, (T).Word X → 𝟙 X ≠ 0 → s.size (𝟙 X) = 1
  trace : ∀ {X Y}, (T).Word X → (T).Word Y → ∀ (f : X ⟶ Y) (g : Y ⟶ X),
    w (comparisonTrace k ((T).pivot p).iso X (f ≫ g)) ≤ s.size f * s.size g
  test : ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ {X Y}, (T).Word X → (T).Word Y → ∀ (f : X ⟶ Y), f ≠ 0 →
    ∃ g : Y ⟶ X, 0 < s.size g ∧ s.size f * s.size g ≤
      K * w (comparisonTrace k ((T).pivot p).iso X (f ≫ g))
  sums : s.HasWordSums
  bend : ∀ {X Y}, (T).Word X → (T).Word Y → ∀ (f : X ⟶ Y), s.size (bent f) = s.size f
  braid : ∀ {X}, (T).Word X → ∃ b : HalfBraiding X, ∀ {Y}, (T).Word Y →
    s.size (b.β Y).hom ≤ 1 ∧ s.size (b.β Y).inv ≤ 1

omit [BraidedCategory D] in
/-- In a fusion category, subquotient dominance supplies a word
retraction for every target. No tensor generator needs to be chosen. -/
theorem word_retract (dom : IsDominant F) (B : (T).Obj) :
    ∃ W, (T).Word W ∧ ∃ (π : W ⟶ B) (i : B ⟶ W), i ≫ π = 𝟙 B := by
  obtain ⟨X,U,f,g,hf,hg⟩ := dom ((T).eval.obj B)
  let := ((IsMultifusionCategory.semisimple (k := k) U).quotient g
    (LocallyFinite.finite_length (k := k) _)).2
  obtain ⟨⟨⟨t, ht⟩⟩⟩ := ((IsMultifusionCategory.semisimple (k := k) (F.obj X)).quotient
    (cokernel.π f) (LocallyFinite.finite_length (k := k) _)).2
  let a := ShortComplex.Splitting.ofExactOfSection (ShortComplex.cokernelSequence f)
    (ShortComplex.cokernelSequence_exact f) t ht hf
  let r : F.obj X ⟶ U := a.r
  have fr : f ≫ r = 𝟙 U := a.f_r
  refine ⟨image (dual (k := k) F) X, (T).word_mem _, InducedCategory.homMk (r ≫ g),
    InducedCategory.homMk (section_ g ≫ f), InducedCategory.hom_ext ?_⟩
  change (section_ g ≫ f) ≫ r ≫ g = 𝟙 _
  rw [Category.assoc, ← Category.assoc f, fr, Category.id_comp, IsSplitEpi.id]

variable (p) (w) (F) in
/-- The estimates of Proposition 6.1 with scalar lifting on every
nonzero target, simultaneously for the same norm. -/
structure ScalarEstimates (r : Sizes D)
    (s : WordNormBounds ((T).pivot p) (T).Word) : Prop extends
    Estimates (F := F) (p := p) (w := w) r s where
  lifts : ∀ B : (T).Obj, 𝟙 B ≠ 0 → s.HasScalarLifts B

/-- The construction of Proposition 6.1 gives Lemma 7.1 as soon as
dominance is available. -/
theorem proposition61_with_lifts [IsAlgClosed k] [F.Additive] [F.Linear k]
    (hw : IsNonarchimedean w) (hc : HasSphericalCompleteness w)
    (hr : Function.Surjective w) (hf : PreservesPivot F q p)
    (c : CentralLift (k := k) F) {r : Sizes D} (h : Hypotheses q w r) :
    ∃ s : WordNormBounds ((T).pivot p) (T).Word, Estimates (F := F) (p := p) (w := w) r s ∧
      (IsDominant F → ∀ B : (T).Obj, 𝟙 B ≠ 0 → s.HasScalarLifts B) := by
  let n := h.toSource.norm hc hr
  let d := dual (k := k) F
  have u : Coherent n := ⟨h.assoc, h.left, h.right⟩
  have v : DualBounds n := ⟨h.cup, h.eval, h.cap⟩
  have g : SourceMark.Central n F := central (n := n) c h.cross
  let a := presentation n d u (cups v) g
  have b : IntegralPresentation.Caps n a ((T).pivot p) :=
    caps n d u (cups v) g p (pivotal v hf)
  let := SimpleClass.fintype k D
  let := SimpleClass.fintype k (T).Obj
  obtain ⟨t, he⟩ := (n.frames (IntegralPresentation.close n a) hw).exists_coordinates
    ((T).pivot p) hw b.cup b.eval b.leftInv b.right b.rightInv b.cap
  refine ⟨t.norm, ⟨?_, t.norm_scalar, t.norm_id, t.norm_trace,
    ⟨t.K ^ 33, one_le_pow₀ t.one_le, t.norm_test⟩,
    IntegralPresentation.wordSums n a h.sums (covers n d u (cups v) g) t,
    t.norm_bent, ?_⟩, ?_⟩
  · intro X Y x y f
    refine t.norm_lift (fun {a b} hab => ?_) ((T).word_mem x) ((T).word_mem y) _ _ ?_
    · obtain ⟨z,hz⟩ := hr b
      exact ⟨z,hab.trans_eq hz.symm,hz.le⟩
    · intro z hz
      refine ⟨(T).word_mem x,(T).word_mem y,z • f,(n.scalar _ _).trans_le hz,?_⟩
      apply InducedCategory.hom_ext
      change F.map (z • f) = x.iso.hom ≫ (z • (x.iso.inv ≫ F.map f ≫ y.iso.hom)) ≫ y.iso.inv
      simp [Linear.comp_smul,Linear.smul_comp]
  · intro X hX
    obtain ⟨e, he⟩ := (IntegralPresentation.closure n a).cross hX
    exact ⟨e, fun hY => ⟨t.norm_good (he hY).1, t.norm_good (he hY).2⟩⟩
  · intro dom B hn
    choose W hW π i hi using fun j : SimpleClass (T).Obj => word_retract dom j.rep
    let : ∀ j, Epi (π j) := fun j => epi_of_epi_fac (hi j)
    intro P hp
    exact t.scalarLifts_of_frame ((n.frames (IntegralPresentation.close n a) hw).target
      ((T).pivot p) hw) rfl (fun _ _ => he) hc hr hn (D := W) hW π hp

/-- Proposition 6.1. A central pivotal tensor functor transports the
source bounds to the full morphism spaces on presented images. -/
theorem proposition61 [IsAlgClosed k] [F.Additive] [F.Linear k]
    (hw : IsNonarchimedean w) (hc : HasSphericalCompleteness w)
    (hr : Function.Surjective w) (hf : PreservesPivot F q p)
    (c : CentralLift (k := k) F) {r : Sizes D} (h : Hypotheses q w r) :
    ∃ s : WordNormBounds ((T).pivot p) (T).Word, Estimates (F := F) (p := p) (w := w) r s := by
  obtain ⟨s,hs,-⟩ := proposition61_with_lifts hw hc hr hf c h
  exact ⟨s,hs⟩

/-- Lemma 7.1 for a dominant central functor. The factorization through
the pullback is recorded by the equation on the cup in `HasScalarLifts`. -/
theorem lemma71 [IsAlgClosed k] [F.Additive] [F.Linear k]
    (hw : IsNonarchimedean w) (hc : HasSphericalCompleteness w)
    (hr : Function.Surjective w) (hf : PreservesPivot F q p)
    (c : CentralLift (k := k) F) {r : Sizes D} (h : Hypotheses q w r) (dom : IsDominant F) :
    ∃ s : WordNormBounds ((T).pivot p) (T).Word, ScalarEstimates p w F r s := by
  obtain ⟨s,hs,hl⟩ := proposition61_with_lifts hw hc hr hf c h
  exact ⟨s,hs,hl dom⟩

end CatLib.Frobenius.CentralNorm
